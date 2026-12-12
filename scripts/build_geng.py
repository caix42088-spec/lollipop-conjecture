"""Build a private, reproducible nauty geng with a direct certification callback."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import urllib.request

BASE = Path(__file__).resolve().parents[1]
os.chdir(BASE)
WORK = BASE / '.work'
WORK.mkdir(exist_ok=True)
SRC = WORK / 'nauty2_9_1'
ARCHIVE = SRC.with_suffix('.tar.gz')
URL = 'https://pallini.di.uniroma1.it/nauty2_9_1.tar.gz'
SHA = '488fa906d10a372c72d2364c5dee48e0f7307004fbe52c2bce50c52de8cd873e'
if not ARCHIVE.exists():
    urllib.request.urlretrieve(URL, ARCHIVE)
if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != SHA:
    raise ValueError('nauty archive hash mismatch')
if not SRC.is_dir():
    with tarfile.open(ARCHIVE) as tar:
        tar.extractall(WORK, filter="data")
# Adapt only the optional platform probes, in the project-local copy.
if os.name == 'nt':
    unavailable = ('HAVE_FLOCKFILE HAS_STDIO_UNLOCK HAVE_PIPE HAVE_WAIT HAVE_WAIT_H '
                   'HAVE_SETENV HAVE_FORK HAVE_ENDIAN_H HAVE_SIGACTION HAVE_SIGPROCMASK '
                   'HAVE_GUNZIP HAVE_TIMES HAVE_GETRUSAGE HAVE_CLOCK_GETTIME '
                   'HAVE_GETTIMEOFDAY HAVE_POPEN HAVE_FSEEKO').split()
    for name in ('gtools.h', 'nauty.h', 'naututil.h'):
        file = SRC / name
        data = file.read_text(encoding='latin1')
        for flag in unavailable:
            data = re.sub(r'(?m)^(#define\s+'+flag+r'\s+)1\b',r'\g<1>0',data)
        file.write_text(data, encoding='latin1')
zig = WORK / 'deps' / 'ziglang' / ('zig.exe' if os.name=='nt' else 'zig')
os.environ['ZIG_GLOBAL_CACHE_DIR'] = str(WORK / 'zig-cache')
os.environ['ZIG_LOCAL_CACHE_DIR'] = str(WORK / 'zig-local-cache')
cc = [str(zig),'cc'] if zig.exists() else [os.environ.get("CC","cc")]
flags = ['-std=gnu11','-O3','-march=native','-fno-sanitize=undefined',
         '-DWORDSIZE=32','-DMAXN=32','-DHAVE_HWPOPCNT=1','-DHAVE_HWLZCNT=1',
         '-DOUTPROC=ht_visit','-DSUMMARY=ht_done','-I',str(SRC)]
if os.name=='nt':
    flags += ['-Wno-deprecated-declarations']
sources = [str(SRC / (stem+'.c')) for stem in
           ('geng','gtools','nauty','nautil','naugraph','schreier','naurng')]
if '--test' in sys.argv:
    check = WORK/'example.c'
    check.write_text('#include "gtools.h"\nvoid ht_visit(FILE*f,graph*g,int n){}\nvoid ht_done(nauty_counter n,double cpu){}\n')
    outfile = WORK / 'gengtest'
elif '--audit' in sys.argv:
    from audit_header import emit
    emit(WORK/'audit_bounds.h')
    flags += ['-I',str(WORK),'-ftrapv']
    check = BASE / 'scripts' / 'audit_all.c'
    outfile = WORK / 'ht_audit'
else:
    check = BASE / 'scripts' / 'ht_enum.c'
    outfile = WORK / 'ht_enum'
if os.name == 'nt':
    outfile = outfile.with_suffix('.exe')
subprocess.run(cc + flags + sources + [str(check),'-o',str(outfile)],check=True)
print(outfile)
