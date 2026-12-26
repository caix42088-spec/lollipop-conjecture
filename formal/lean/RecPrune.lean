import RecNumbers
import PreciseLive
import MidTest

namespace Lollipop.RecSpec
open Medium (S T cutoff)
set_option maxHeartbeats 30000000
set_option maxRecDepth 9000

def smallCases : List (List (Nat × Nat)) := [
  [(4,2),(4,3),(5,2),(5,3),(5,4),(5,5),(6,7),(6,8)],
  [(5,2),(5,3),(5,4),(6,4),(6,7),(6,8)],
  [(5,2),(5,3),(6,2),(6,3),(6,4),(6,5),(6,7),(7,9),(7,10)],
  [(6,2),(6,3),(6,4),(7,5),(7,9)],
  [(7,2),(7,5),(7,9),(8,11)],
  [(7,2)],[],[],[(11,23)],[(11,23)]]

def small (N h a : Nat) := ((smallCases[N-8]?).getD []).contains (h,a)

def exception (N h a : Nat) : Bool :=
  decide ((N=8 ∧ h=4 ∧ a=2) ∨ ((N=8 ∨ N=9) ∧ h=5 ∧ a=3))

def floorU (N h a : Nat) : Nat :=
  if small N h a then (if exception N h a then 2 else 1) else 0

def neg (N e W U z B J m : Int) : Bool :=
  let v := (2*N+e)*(W-B)-U-z+J
  let s := 2*e*W-(4*e+4*N)*B+2*J
  decide (0<B ∧ 8*B*(2*e*v+s*(2*m)-2*B*(2*m)^2)+(max 0 (s-8*B*m))^2 < 0)

def reject (N h a k d SN sh tn th z m : Int) : Bool :=
  let Q := 10000^2*a*h
  let p := 6*10000*a*h
  let t := N-h
  let e := h*(h-1)-2*a
  let δ := max 2 (h-a)
  let B := Q*sh-p*(k+t*d)
  let J := Q*th-max (3*Q*δ*h*(h+1)) (3*Q*δ*(h*(h+1)-2*a)+24*h*(k-10000*h)^2)-
    t*max (6*Q*δ*h) (24*a*d^2)
  decide (4*(k-10000*h) ≤ 10000*a*(h+1) ∧ 4*d ≤ 10000*h*(h+1)) &&
    neg N e (Q*SN) (Q*tn) (Q*z) B J m

def test (N h a : Nat) : Bool :=
  let b := numbers.block h a
  decide (h ≤ 20) && reject N h a b.k b.d (S N N) (S N h) (T N N) (T N h)
    (cutoff N) (floorU N h a)

def verify (N : Nat) := every (fun h =>
  if h < 4 then true else ((((PreciseGrid.residuals[N-8]?).getD [])[h-2]?).getD []).all (test N h)) N

theorem all_tests : every (fun j => verify (j+8)) 23 = true := by decide +kernel
#print axioms all_tests
end Lollipop.RecSpec