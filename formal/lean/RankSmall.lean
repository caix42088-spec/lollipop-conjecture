import Rank

namespace Lollipop.Rank.SmallOrder
set_option maxHeartbeats 2000000

structure Fraction where
  num : Nat
  den : Nat
  deriving Repr

def lt (a b : Fraction) : Bool := a.num*b.den < b.num*a.den

def c2 (p : Nat) := p*(p-1)/2

def s6 (n t : Nat) := t*(t+1)*(3*n-2*t-1)
def q6 (n t : Nat) :=
  (2*n+1)*t*(t+1)*(2*t+1) - (3*t^2*(t+1)^2+3*n*t*(t+1))

def j6 (n p t : Nat) :=
  (p*(p-1)+2*t)*s6 n t+3*p*(p-1)^2+6*t*(p-1)^2+6*t*(p+1)+12-q6 n t

def tail6 (t m j : Nat) :=
  let a := 2*t-m
  let k := min j (a-j)
  12*k*j*(a-j)+2*k*(k-1)*(2*k-1)-6*a*k*(k-1)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => f (j+1) + sumTo f j

def Lvalue (n p : Nat) : Fraction :=
  let t := n-p
  let m := c2 p+t
  let base := p*j6 n p t-12*n
  let corr := if 4*t ≤ 2*p*(m+1-2*t) ∧ 2*t ≤ m+1 then 0 else
    sumTo (fun j => p*tail6 t m j+6*(p-1)*(4*t+4*p*j*t-2*p*j*(m+j))) t
  ⟨base+corr,p⟩

def Dvalue (n p : Nat) : Fraction :=
  let t := n-p
  let m := c2 p+t-1
  let den := p*(p-2)
  let base := den*(j6 n p t+6*p*t-2*s6 n t)+24*p*t
  let gpos := 4*t*(p-2)+2*t
  let gneg := (p+3)*(p-2)
  let core := 6*(p-2)*(gneg-gpos)
  let corr := if 4*p*t ≤ 2*den*(m+1-2*t) ∧ gpos ≤ gneg+2*den*(m+1-2*t) ∧ 2*t ≤ m+1
    then 0 else sumTo (fun j =>
      den*tail6 t m j + 6*(4*p*t+4*den*j*t-2*den*j*(m+j)) +
      6*(p-2)*(gpos+4*den*j*t-(gneg+2*den*j*(m+j)))) t
  ⟨base+core+corr,den⟩

inductive Entry where
  | L (p : Nat)
  | D (p : Nat)
  deriving DecidableEq, Repr, BEq

def val (n : Nat) : Entry → Fraction
  | .L p => Lvalue n p
  | .D p => Dvalue n p

def K (n : Nat) := (n+(21*n*n).sqrt)/10
def R (n k : Nat) := n*n+n*k-5*k*k

def win (n k : Nat) : Entry := .L (if 3*k-3 ≤ R n k then k+1 else k)
def outside (n k : Nat) : Nat := if 3*k-9 ≤ R n k then k+1 else k

def runner (n k : Nat) : Entry :=
  if n = 6 then .L 2
  else if n = 7 then .D 4
  else if R n k < 3*k-3 then .L (k+1)
  else if R n k < 6*k then .L k
  else if R n k ≤ 10*k-n-2 then .D (k+1)
  else .L (k+2)

def valid (n : Nat) : Entry → Bool
  | .L p => 2 ≤ p && p ≤ n
  | .D p => 4 ≤ p && p < n

def checkN (n : Nat) : Bool :=
  let k := K n
  let w := win n k
  let s := runner n k
  let d := outside n k
  let a := val n w
  let b := val n s
  let c := Dvalue n d
  (n ≥ 6 && n ≤ 144 && 5*k*k ≤ n*n+n*k && n*n+n*(k+1) < 5*(k+1)*(k+1)) &&
  (valid n w && valid n s && valid n (.D d)) &&
  lt b a && (List.range (n+1)).all fun p =>
    (p < 2 || (Entry.L p == w || Entry.L p == s || lt (Lvalue n p) b)) &&
    (p < 4 || p == n || ((Entry.D p == s || lt (Dvalue n p) b) &&
      (p == d || lt (Dvalue n p) c)))

def checked (lo len : Nat) : Bool :=
  (List.range len).all (fun j => checkN (lo+j))

end Lollipop.Rank.SmallOrder
