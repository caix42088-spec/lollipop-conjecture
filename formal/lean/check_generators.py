"""Regenerate optional data in a temporary directory and compare the Lean source.
No working-tree file is overwritten. Use Python 3.10+ with the standard library.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import hashlib

root=Path(__file__).resolve().parent
def digest(p):
    return hashlib.sha256(p.read_text(encoding='utf-8-sig').replace('\r\n','\n').encode()).hexdigest()
tasks=['generate.py 7','generate.py cases','eight.py','midgen.py','lowergen.py','shortergen.py',
       'compactgen.py','precisegen.py','recgen.py','sparsegen.py','rootgen.py','domain_gen.py']
with tempfile.TemporaryDirectory() as tmp:
    for task in tasks:
        name,*args=task.split()
        p=subprocess.run([sys.executable,'-S','-B','-X','utf8',str(root/name),*args],
                         cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:
            sys.exit(p.stdout.decode('utf-8','replace')[-1800:])
        print(task,'ok',flush=True)
    files=sorted(Path(tmp).glob('*.lean'))
    mismatch=[p.name for p in files if not (root/p.name).is_file() or digest(p)!=digest(root/p.name)]
    if mismatch:
        sys.exit('Check these files: '+str(mismatch))
    print('Lean sources matched after newline normalization:',len(files))
