"""Generate positivity certificates on boxes for Lean's kernel to check.

Integer polynomial algebra in this generator is untrusted. Lean independently
verifies each expansion and each positivity implication.
"""
from pathlib import Path
import sys
import json
from math import comb,gcd
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'proof'))
from bernstein import X,Y,Z

def polynomials(small):
    x,v,w=X,Y,Z
    r=x*w
    c=1-v-w
    b=1000*(1+w)*(3-2*x+2*r)-6000*x*w*w-(2-2*x+x*v)*((1125*v+6300*w*w) if small else (750*v+4500*w))
    s=1000*(1+r)*(1+2*r)
    u=s-2*x*x*b
    g=24*(134*(1+r)**5+125*r*(1+r)**4)-25*(2*r+x*x*c)*(s-x*x*b)
    j=4*b*g-25*c*u*u
    return {'G':g,'U':-u,'J':j,'N':-u-21,'B':b}

def boxes():
    data=json.loads((ROOT/'results'/'independent_boxes.json').read_text())
    for k,group in data.items():
        if not isinstance(group,list):continue
        for x1,x2,v1,v2,cond in group:
            reg=((x1,x2,1000),(v1,v2,1000),(0,1,144))
            yield reg,v2<=100,{'near':'N','negative slope':'UG','quadratic':'J'}[cond]

# Expand p(x) in the basis (d*x-a)^i(b-d*x)^(k-i),
# clearing denominators using [d*(b-a)]^k.
def lift(data,reg):
    scale=1
    deg=[]
    for axis,(a,b,d) in enumerate(reg):
        k=max(e[axis] for e in data)
        deg.append(k)
        scale*=(d*(b-a))**k
        new={}
        for e,c in data.items():
            j=e[axis]
            for i in range(k+1):
                coeff=d**(k-j)*sum(comb(j,t)*b**t*a**(j-t)*comb(k-j,i-t)
                     for t in range(max(0,i-k+j),min(i,j)+1))
                f=e[:axis]+(i,)+e[axis+1:]
                new[f]=new.get(f,0)+coeff*c
        data=new
    g=gcd(scale,*data.values())
    return scale//g,tuple(deg),{e:c//g for e,c in data.items()}

def term(t,d):
    return (t+'^'+str(d) if d>1 else t) if d else ''

def poly(data,deg,depth=0,head=()):
    if depth==len(deg):return '(lit '+str(data[head])+')'
    a,b='aXbYcZ'[2*depth:2*depth+2]
    k=deg[depth]
    def branch(i):
        cof=poly(data,deg,depth+1,head+(i,))
        return '*'.join(u for u in (term(a,i),term(b,k-i),cof) if u)
    return '('+(' +\n'+' '*(4+depth) if depth<2 else ' + ').join(branch(i) for i in range(k+1))+')'

header="""/- Proofs of closed-box inequalities. No external tactic or library needed.
   Generated from integer identities checked again by the Lean kernel.
   Relative to Sections 7.3-7.4 the variables x, v, w are unchanged.
   The functions B₁, B₂, S, U, G and J represent 6000β, 6000β, 6000s,
   6000U, 150000G and 900000000(4βG-cU²) respectively.
   A box certificate is a positive linear combination of products of
   powers of the six nonnegative distances to the boundary hyperplanes. -/
import Init

namespace Lollipop.Domain
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option Elab.async false

def B₁ (x v w : Rat) := 1000*(1+w)*(3-2*x+2*x*w) - 6000*x*w^2 -
    (2-2*x+x*v)*(1125*v+6300*w^2)
def B₂ (x v w : Rat) := 1000*(1+w)*(3-2*x+2*x*w) - 6000*x*w^2 -
    (2-2*x+x*v)*(750*v+4500*w)
def S (x w : Rat) := 1000*(1+x*w)*(1+2*x*w)
def U (x w b : Rat) := S x w - 2*x^2*b
def G (x v w b : Rat) := 24*(134*(1+x*w)^5+125*x*w*(1+x*w)^4)
        -25*(2*x*w+x^2*(1-w-v))*(S x w-x^2*b)
def J (x v w b : Rat) := 4*b*G x v w b - 25*(1-w-v)*(U x w b)^2
"""

def form(l,small):
    beta='(B'+('₁' if small else '₂')+' x v w)'
    return {'B':beta,'J':f'J x v w {beta}','G':f'G x v w {beta}',
        'U':f'-(U x w {beta})','N':f'-(U x w {beta})-21'}[l]

header+="""
structure P where
  val : Rat
  nonneg : 0 ≤ val

private def plus (x y : P) : P := ⟨x.val+y.val,Rat.add_nonneg x.nonneg y.nonneg⟩
private def times (x y : P) : P := ⟨x.val*y.val,Rat.mul_nonneg x.nonneg y.nonneg⟩
private def pw (x : P) (i : Nat) : P := ⟨x.val^i,Rat.pow_nonneg x.nonneg⟩
private def lit (n : Nat) : P := ⟨(n:Rat),Rat.natCast_nonneg⟩
local infixl:65 " +ₚ " => plus
local infixl:70 " *ₚ " => times
local infixr:80 " ^ₚ " => pw
private theorem pl (x y : P) : (x +ₚ y).val = x.val+y.val := rfl
private theorem tm (x y : P) : (x *ₚ y).val = x.val*y.val := rfl
private theorem po (x : P) (i : Nat) : (x ^ₚ i).val = x.val^i := rfl
private theorem ltval (n : Nat) : (lit n).val = (n:Rat) := rfl
"""

def generate(P,reg,name,text):
    # An explicit small positive constant makes it sufficient to prove >=0.
    mult=100000
    data={e:int(c) for e,c in (mult*P-1).a.items()}
    k,d,terms=lift(data,reg)
    assert all(c>0 for c in terms.values())
    expr=poly(terms,d).replace('+',' +ₚ ').replace('*',' *ₚ ').replace('^',' ^ₚ ')

    hyps=' '.join(f'(h{i} : {a} ≤ {q}*{z}) (r{i} : {q}*{z} ≤ {b})'
         for i,((a,b,q),z) in enumerate(zip(reg,'xvw')))
    unfolds=' '.join(y for y in ('J','G','U','S','B₁','B₂') if y in text or
                        (y in ['G','U'] and 'J' in text) or (y=='S' and ('G' in text or 'J' in text or 'U' in text)))
    return f"""
private def {name} (a X b Y c Z : P) : P :=
  {expr}

private theorem {name}_expand (x v w : Rat) {hyps} :
    ({name} ⟨1000*x-{reg[0][0]},by grind⟩ ⟨{reg[0][1]}-1000*x,by grind⟩
         ⟨1000*v-{reg[1][0]},by grind⟩ ⟨{reg[1][1]}-1000*v,by grind⟩
         ⟨144*w,by grind⟩ ⟨1-144*w,by grind⟩).val = {k} * ({mult}*({text})-1) := by
  simp only [{name},pl,tm,po,ltval,{unfolds.replace(' ',',')}]
  grind

theorem {name}_result (x v w : Rat) {hyps} :
    0 < {text} := by
  have h : 0 ≤ {k} * ({mult}*({text})-1) := by
    rw [← {name}_expand x v w h0 r0 h1 r1 h2 r2]
    exact P.nonneg _
  grind
"""

conclusion="""
def β (x v w : Rat) := if v*1000 ≤ 100 then B₁ x v w else B₂ x v w
def Works (x v w b : Rat) : Prop :=
  0 < J x v w b ∨ (0 < G x v w b ∧ U x w b < 0)

private theorem beta_aux {x v w z : Rat}
    (xl : 0 ≤ x) (xh : x ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (wl : 0 ≤ w) (wh : 144*w ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 800) :
    0 < 1000*(1+w)*(3-2*x+2*x*w)-6000*x*w^2-(2-2*x+x*v)*z := by
  have a := Rat.mul_le_mul_of_nonneg_left vh xl
  have b := Rat.mul_nonneg xl vl
  have c := Rat.mul_le_mul_of_nonneg_right (show 2-2*x+x*v ≤ 2-x by grind) zl
  have d := Rat.mul_le_mul_of_nonneg_left zh (show 0 ≤ 2-x by grind)
  have e := Rat.mul_le_mul_of_nonneg_left wh wl
  have f := Rat.mul_le_mul_of_nonneg_right xh (Rat.mul_nonneg wl wl)
  grind

theorem beta_positive {x v w : Rat}
    (xl : 0 ≤ x) (xh : x ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (wl : 0 ≤ w) (wh : 144*w ≤ 1) : 0 < β x v w := by
  have h := Rat.mul_le_mul_of_nonneg_left wh wl
  have g := Rat.mul_nonneg wl wl
  unfold β
  split
  · unfold B₁
    apply beta_aux xl xh vl vh wl wh <;> grind
  · unfold B₂
    apply beta_aux xl xh vl vh wl wh <;> grind

theorem near_box {x v w : Rat} (a : 520 ≤ 1000*x) (b : 1000*x ≤ 600)
    (c : 0 ≤ v) (d : 1000*v ≤ 60) (e : 0 ≤ w) (f : 144*w ≤ 1) :
    U x w (β x v w) < -21 := by
  have h := box24N_result x v w a b (by grind) d (by grind) f
  have k : β x v w=B₁ x v w := by unfold β; split <;> grind
  rw [k]
  grind
"""

def rest(boxes):
    tail=conclusion
    for i,(box,sm,flag) in enumerate(boxes[:-1]):
        b='B₁' if sm else 'B₂'
        hyps=' '.join(f'(h{j} : {a} ≤ {q}*{z}) (r{j} : {q}*{z} ≤ {b})'
             for j,((a,b,q),z) in enumerate(zip(box,'xvw')))
        args='x v w h0 r0 h1 r1 h2 r2'
        code=(f'  exact .inl (box{i}J_result {args})' if flag=='J' else
            f'  have h := box{i}U_result {args}\n  exact .inr ⟨box{i}G_result {args},by grind⟩')
        tail+=f"""
private theorem cell{i} (x v w : Rat) {hyps} :
    Works x v w ({b} x v w) := by
{code}
"""
    tree1=('1000*x ≤ 520',
          ('1000*x ≤ 505',('1000*v ≤ 20',0,1),('1000*v ≤ 20',2,3)),
          ('600 ≤ 1000*x',5,('1000*x ≤ 540',18,19)))
    def row(i):
        return ('1000*v ≤ 550',('1000*v ≤ 350',i,i+1),('1000*v ≤ 750',i+2,i+3))
    tree2=('1000*x ≤ 520',4,
           ('1000*x ≤ 600',('1000*x ≤ 570',('1000*v ≤ 320',20,21),('1000*v ≤ 320',22,23)),
            ('1000*x ≤ 700',row(6),('1000*x ≤ 900',row(10),row(14)))))
    def decision(tree,level=1):
        if type(tree)==int:
            return f'apply cell{tree} <;> grind'
        cond,lo,hi=tree
        pad='  '*level
        return f'by_cases h{level} : {cond}\n{pad}· '+decision(lo,level+1)+f'\n{pad}· '+decision(hi,level+1)
    for i,t in enumerate([tree1,tree2],1):
        rule=('1000*v ≤ 100' if i==1 else '100 ≤ 1000*v')
        tail+=f"""
private theorem cover{i} {{x v w : Rat}}
    (xl : 0 ≤ x) (xh : x ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (wl : 0 ≤ w) (wh : 144*w ≤ 1) (region : {rule})
    (outside : 1000*x ≤ 520 ∨ 600 ≤ 1000*x ∨ 60 ≤ 1000*v) :
    Works x v w (B{('₁' if i==1 else '₂')} x v w) := by
  {decision(t)}
"""
    tail+="""
theorem outside_boxes {x v w : Rat}
    (xl : 0 ≤ x) (xh : x ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (wl : 0 ≤ w) (wh : 144*w ≤ 1) (c : 0 ≤ 1-w-v)
    (outside : 1000*x ≤ 520 ∨ 600 ≤ 1000*x ∨ 60 ≤ 1000*v) :
    0 < β x v w ∧ 0 < G x v w (β x v w) ∧
    (U x w (β x v w) < 0 ∨ 0 < J x v w (β x v w)) := by
  have pos := beta_positive xl xh vl vh wl wh
  have works : Works x v w (β x v w) := by
    unfold β
    split
    · exact cover1 xl xh vl vh wl wh (by grind) outside
    · exact cover2 xl xh vl vh wl wh (by grind) outside
  refine ⟨pos, ?_⟩
  rcases works with j|⟨g,u⟩
  · refine ⟨?_,.inr j⟩
    have sq (z : Rat) : 0 ≤ z^2 := by
      by_cases h : 0 ≤ z
      · exact Rat.pow_nonneg h
      · have t := Rat.pow_nonneg (n:=2) (show 0 ≤ -z by grind)
        grind
    have hm := Rat.mul_nonneg c (sq (U x w (β x v w)))
    unfold J at j
    apply Rat.lt_of_mul_lt_mul_left (c:=β x v w) _ (by grind)
    grind
  · exact ⟨g,.inl u⟩

#print axioms Lollipop.Domain.outside_boxes
#print axioms Lollipop.Domain.near_box
end Lollipop.Domain
"""
    return tail

def main():
    regs=list(boxes())
    forms=[polynomials(False),polynomials(True)]
    lines=[header]
    for i,(box,small,flags) in enumerate(regs):
        for flag in flags:
            lines.append(generate(forms[small][flag],box,'box'+str(i)+flag,form(flag,small)))
    lines.append(rest(regs))
    text=''.join(lines)
    dest=ROOT/'lean'/'Domain.lean'
    dest.write_text(text,encoding='utf8',newline='\n')
    print(dest,len(text))

if __name__=='__main__':
    main()
