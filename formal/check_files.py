"""Check packaged hashes, source coverage, and the recorded build report."""
import hashlib
import json
import re
from pathlib import Path

root=Path(__file__).resolve().parent
def require(ok,message):
    if not ok:raise SystemExit(message)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
items=(root/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines()
seen=set()
for line in items:
    h,name=line.split('  ',1)
    p=(root/name).resolve()
    require(root in p.parents and name not in seen and p.is_file(),name)
    require(sha(p)==h,'Hash mismatch for '+name)
    seen.add(name)
r=json.loads((root/'evidence'/'report.json').read_text(encoding='utf8'))
require(r['roots']==['Main'],'Unexpected build target')
mods=r['modules']
todo=['Main']
done=set()
while todo:
    name=todo.pop()
    if name in done:continue
    require(re.fullmatch('[A-Za-z0-9_]+',name) and name in mods,name)
    entry=mods[name]
    p=root/'lean'/(name+'.lean')
    require(entry['source']==sha(p) and entry['exit']==0,name)
    log=root/'evidence'/'logs'/(name+'.log')
    require(sha(log)==entry['log'],name+' log')
    body=p.read_text(encoding='utf-8-sig')
    ds=[d for row in re.findall(r'^import[ \t]+([^\n]+)',body,re.M) for d in row.partition('--')[0].split() if d!='Init']
    require(ds==entry['deps'],name+' dependencies')
    done.add(name)
    todo.extend(ds)
require(done==set(mods),'Unexpected modules in report')
require({p.stem for p in (root/'lean').glob('*.lean')}==done|{'Examples'},'Additional or missing Lean source')
print('OK:',len(seen),'packaged files and',len(done),'Lean modules in the recorded build.')
print('To verify the mathematics, build from source with lean/rebuild.py.')
