"""Rebuild the Lean development from source in a separate directory.
No witness generator, external library, or pre-existing .olean is required.
Use a fresh --out directory for the first run. --resume is for local edits.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parent
sha=lambda data:hashlib.sha256(data).hexdigest()
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--lean',default='lean')
ap.add_argument('--out',type=Path,default=root.parent/'build')
ap.add_argument('--resume',action='store_true')
ap.add_argument('--jobs',type=int,default=3)
ap.add_argument('targets',nargs='*')
args=ap.parse_args()
exe=shutil.which(args.lean)
if not exe:sys.exit('Set --lean to Lean 4.36.0.')
exe=str(Path(exe).resolve())
out=args.out.resolve()
if out==root or root in out.parents:sys.exit('Choose a build directory outside lean/.')
out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()) and not args.resume:sys.exit('Build directory already exists. Choose a new --out.')
env=dict(os.environ,LEAN_PATH=str(out))
version=subprocess.check_output([exe,'--version'],env=env,text=True,encoding='utf8').strip()
print(version,flush=True)
sources={}
deps={}
def visit(m):
    if m in sources:return
    if not re.fullmatch(r"[A-Za-z0-9_]+",m):raise ValueError(m)
    data=(root/(m+'.lean')).read_bytes()
    src=data.decode('utf-8-sig')
    if re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by|extern|ofReduceBool)\b',re.sub(r'(?s)/-.*?-/|--[^\n]*','',src)):
        raise ValueError('Inspect forbidden construct in '+m)
    sources[m]=data
    deps[m]=[]
    for line in re.findall('^import[ \t]+([^\\n]+)',src,flags=re.M):
        for name in line.partition('--')[0].split():
            if name in ('Init','Std','Lean'):continue
            deps[m].append(name)
            visit(name)
for m in args.targets or ['Main']:visit(m)
hashes={}
def build(m):
    data=sources[m]
    sig=sha(data+version.encode()+''.join(hashes[x] for x in deps[m]).encode())
    src=out/(m+'.lean')
    log=out/(m+'.log')
    obj=out/(m+'.olean')
    check=out/(m+'.json')
    if args.resume and check.exists() and obj.exists() and log.exists() and src.exists():
        old=json.loads(check.read_text(encoding='utf8'))
        if (old['sig']==sig and old['object']==sha(obj.read_bytes()) and
            old['log']==sha(log.read_bytes()) and src.read_bytes()==data):
            return sig,old
    src.write_bytes(data)
    t=time.monotonic()
    p=subprocess.run([exe,'-j2','-o',obj.name,src.name],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log.write_bytes(p.stdout)
    content=p.stdout.decode('utf8','replace')
    if p.returncode or re.search(r'sorryAx|ofReduceBool|native_decide|declaration uses .sorry.',content):
        print(content[:2400],flush=True)
        raise ValueError('Lean failed in '+m)
    for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',content):
        bad={x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
        if bad:raise ValueError((m,bad))
    item={'module':m,'sig':sig,'source':sha(data),'object':sha(obj.read_bytes()),'log':sha(p.stdout),
          'deps':deps[m],'seconds':round(time.monotonic()-t,2),'exit':p.returncode}
    check.write_text(json.dumps(item),encoding='utf8')
    print(f'{m}   {item["seconds"]}s',flush=True)
    return sig,item
todo=set(sources)
active={}
stats={}
with cf.ThreadPoolExecutor(max_workers=args.jobs) as workers:
    while todo or active:
        ready=sorted((x for x in todo if all(y in hashes for y in deps[x])),
                     key=lambda m:(not m.startswith('Tables'),not m.startswith('Batch'),-len(sources[m]),m))
        for m in ready[:max(0,args.jobs-len(active))]:
            active[workers.submit(build,m)]=m
            todo.remove(m)
        if not active:raise ValueError('cycle '+str(todo))
        for task in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
            m=active.pop(task)
            hashes[m],stats[m]=task.result()
if any((root/(m+'.lean')).read_bytes()!=s for m,s in sources.items()):
    sys.exit('Source files changed during this run. Repeat the verification.')
report={'lean':version,'roots':args.targets or ['Main'],'modules':{m:stats[m] for m in sorted(stats)}}
(out/'report.json').write_text(json.dumps(report,indent=2),encoding='utf8')
print('OK:',len(stats),'Lean modules checked.',flush=True)
