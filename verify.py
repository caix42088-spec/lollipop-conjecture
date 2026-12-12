"""Recompute the proof certificates. Python >=3.10, no third-party imports.
Default settings use only the standard library. Use --lean and --c for
additional independent checks, and --report FILE.json to save the results.
"""
from __future__ import annotations
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE),str(BASE/'proof'),str(BASE/'scripts')]
import finite
import large
import small
import optimizer
import check_audit
import check_boxes
import check_census
import check_optimizer
from bernstein import check

WIN=os.name=='nt'
EXT='.exe' if WIN else ''

def run_checked(cmd,env=None):
    r=subprocess.run([str(a) for a in cmd],cwd=BASE,env=env,
        capture_output=True,encoding='utf8',errors='replace',
        creationflags=subprocess.CREATE_NO_WINDOW if WIN else 0)
    if r.returncode:
        raise RuntimeError(f'{cmd[0]} returned {r.returncode}\n{r.stdout}\n{r.stderr}')
    return r.stdout.strip()

def verify_lean():
    local=BASE/'.work'/'lean-4.36.0-windows'/'bin'/('lean'+EXT)
    lean=os.environ.get('LEAN') or (str(local) if local.is_file() else shutil.which('lean'))
    if not lean:
        raise FileNotFoundError('set LEAN to a Lean 4.36.0 executable')
    info={'version':run_checked([lean,'--version'])}
    files=sorted((BASE/'lean').glob('*.lean'))
    required={'Blocks','Clique','Comparison','Diameter','Domain','Exterior','Flow','Local',
              'Network','Optimizer','Reduction'}
    check(required<={f.stem for f in files},'missing Lean module')
    for file in files:
        print('   ',file.name,flush=True)
        stdout=run_checked([lean,'-j','1','-s','65536','-DwarningAsError=true',file])
        check('sorryAx' not in stdout and 'Lean.ofReduceBool' not in stdout and
              'depends on axioms:' in stdout,('axiom report',file,stdout))
        info[file.name]=stdout.splitlines()
    return info

def verify_c():
    w=BASE/'.work'
    w.mkdir(exist_ok=True)
    zig=w/'deps'/'ziglang'/('zig'+EXT)
    env=os.environ.copy()
    if zig.is_file():
        cc=[str(zig),'cc']
        env['ZIG_GLOBAL_CACHE_DIR']=str(w/'zig-cache')
        env['ZIG_LOCAL_CACHE_DIR']=str(w/'zig-local-cache')
    else:
        cc=[env.get('CC') or shutil.which('clang') or shutil.which('gcc') or 'cc']
    with tempfile.TemporaryDirectory(prefix='verify_',dir=w) as tmp:
        exe=Path(tmp)/('check_finite'+EXT)
        cmd=cc+['-std=c17','-O2','-ftrapv','-Wall','-Wextra']
        if zig.is_file() or 'clang' in cc[0]:
            cmd+=['-fsanitize=signed-integer-overflow,integer-divide-by-zero','-fsanitize-trap=all']
        run_checked(cmd+[BASE/'scripts'/'check_finite.c','-o',exe],env)
        value=run_checked([exe])
    check(value.startswith('ok: 105657930 triples') and '265 clique cases, 487344 tails' in value,
          'unexpected finite audit output')
    return value

def source_hashes():
    inputs=[BASE/'optimizer.py',BASE/'verify.py',BASE/'check.py']
    for folder in ('proof','scripts','lean'):
        inputs+=sorted(p for p in (BASE/folder).iterdir()
                        if p.is_file() and p.suffix in {'.py','.c','.lean'} and p.name!='typeset.py')
    return {str(f.relative_to(BASE).as_posix()):sha256(f.read_bytes()).hexdigest() for f in inputs}

def verify():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',action='store_true')
    parser.add_argument('--c',action='store_true')
    parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    out={'python':sys.version.split()[0],'sha256':source_hashes()}
    start=monotonic()
    def step(name,func):
        t=monotonic()
        print(f'[{t-start:7.2f}s] {name} ...',flush=True)
        out[name]=func()
        print(f'    passed ({monotonic()-t:.2f}s)',flush=True)

    step('unbounded_boxes',large.run)
    check(sum(r['leaves'] for r in out['unbounded_boxes'])==37,'box partition')
    step('fixed_interpolation_boxes',check_boxes.run)
    check(sum(len(t) if isinstance(t,list) else 1 for t in out['fixed_interpolation_boxes'].values())==27,
          'independent partition')
    step('small_orders',small.run)
    check(sum(t['tested_graphs_including_duplicates'] for t in out['small_orders'])==98604,'small order count')
    step('finite_block_comparison',finite.run)
    stats=out['finite_block_comparison']
    check(stats==dict(tail_bins=629,N_h_pairs=23797,N_h_ell_triples=105657930,
        basic_bins=186163,clique_reductions=265,refined_points=435505),'parameter counts')
    print('   ',stats,flush=True)
    step('all_directions_6_to_120',check_optimizer.all_pairs)
    step('optimizer_11_to_3000',check_optimizer.scan)
    step('geng_histograms_6_to_11',check_census.check_data)
    step('saved_enumeration_records',check_audit.run)
    saved=out['saved_enumeration_records']
    check(saved['graphs']==11989733 and saved['directed_equations']==1073950888
          and saved['resistance_profiles']==24201794,'unpruned audit counts')
    for n in range(6,12):
        data=json.loads((BASE/'results'/f'enum_{n}'/'report.json').read_text(encoding='utf8'))
        p,t,value=optimizer.answer(n)
        check(data['q']==p and data['best_lollipop']==str(value),('optimizer versus geng',n))
        check(data['at_or_above'][0]['score']==str(value),('geng value',n))
        check(finite.target(n)==(value,p),('target',n))
    if args.lean:
        step('lean',verify_lean)
    if args.c:
        step('independent_c_full_scan',verify_c)
    out['status']='all requested checks passed'
    if args.report:
        args.report.parent.mkdir(exist_ok=True,parents=True)
        args.report.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    print(f'{out["status"]} ({monotonic()-start:.2f}s)')
    print('The graph-to-inequality arguments still require mathematical review.')

if __name__=='__main__':
    verify()
