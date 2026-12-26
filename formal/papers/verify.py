"""Exact verification for the second-extremum manuscript. No network, Python >=3.10."""
from pathlib import Path
import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import classification
import finite
import large
import small
from bernstein import check


def coarse_constants():
    # Rounding at .56 n, n >= 145. Near region h >= 144, N >= 240.
    a=Q(14,25)
    check((1-a)*145+Q(1,2)<Q(82,100)*(a*145-Q(3,2)), 'rounded upper ratio')
    check(1-a<Q(82,100)*a and 1-a>Q(2,3)*a, 'rounding slopes')
    check(a*145-Q(3,2)>79,'rounded h')
    t=Q(82,100)
    check(t*(t+Q(1,79))*(3+t+Q(2,79))/3<Q(876,1000)<Q(78,79)*Q(7,6),'attained lower')
    # Ratios for the large-block missing-edge comparisons.
    check(Q(3,2)*(Q(1,2)+Q(3,288))<Q(95,100)*Q(22,27),'many missing edges')
    check(2*(1+Q(1,144))<3*(1-Q(19,144)) and Q(2,9)*144>13,'few missing edges')
    y=Q(12,25)
    check(y*(y+Q(1,240))*(3-2*y+Q(2,240))/3<Q(159,1000),'2S bound')
    x=Q(13,25)
    check(x*x-x/240-Q(2,240**2)>Q(268,1000),'2L bound')
    check(Q(7,1000)*24>Q(159,1000)+Q(3,480),'rank cutoff clique')
    check(Q(7,1000)*24>13*Q(3,5)**2/240,'rank cutoff deletion')
    check(Q(13*14,12)*(3-Q(24,240))>43>Q(19,30)*25,'secondary block')
    check(Q(19,30)*Q(268,1000)>Q(169,1000)>Q(159,1000)+Q(3,480),'loss margin')
    check(Q(159,1000)+Q(6,240**2)<Q(160,1000),'exterior gain')
    # 2m M + 4D <= 2 n N/143 + 12.
    check(Q(268,1000)*x-Q(2*241,143*240**2)-Q(12,240**3)>Q(13,100),'two units')
    check(Q(268,1000)*Q(238,240)>Q(26,100),'one unit')
    return True


def compute():
    stats=Counter()
    out={'python':sys.version.split()[0],'source_sha256':{
        p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(ROOT.glob('*.py'))}}
    out['constants']=coarse_constants()
    out['large_certificates']=large.run()
    check(sum(t['leaves'] for t in out['large_certificates'])==37,'Bernstein subdivision')
    print('Large-block certificates and margins passed.',flush=True)
    out['arithmetic']=classification.arithmetic()
    out['direct_systems']=classification.direct_checks()
    out['witness_orientations']=classification.outward_tests()
    print('Candidate formulas and all sizes through 144 passed.',flush=True)
    out['small_orders']=small.small(stats)
    print('Orders 6, 7, 8:',out['small_orders'],flush=True)
    totals,cores,low=finite.run(verbose=True)
    out['slices']=totals
    out['low_ranks']=low
    out['surviving_cores']=cores
    check(totals['N_h_ell_triples']==105658134,'finite domain')
    small.sparse_cases(low,stats)
    out['least_exception_margin']=small.exceptions(cores,stats)
    out['least_forest_margin']=classification.forests(cores,stats)
    out['counts']=dict(stats)
    check(sum(totals['single_'+str(i)] for i in range(3))==len(cores),'core count')
    check(len([1 for n,p,A in cores if A>=2])==31,'exceptional profiles')
    out['status']='All computational checks passed. Mathematical review still required.'
    print(out['counts'], flush=True)
    print(out['least_exception_margin'],out['least_forest_margin'],flush=True)
    print(out['status'])
    return out


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report',type=Path,help='new JSON path to create')
    args=parser.parse_args()
    result=compute()
    if args.report:
        with args.report.open('x',encoding='utf8') as f:
            json.dump(result,f,default=str,ensure_ascii=False,indent=2)
            f.write('\n')
