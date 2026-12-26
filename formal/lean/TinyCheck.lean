import MidTest
import TinyGrid
namespace Lollipop.Assembly.Residual
open Lollipop.Medium (S T cutoff)
set_option maxHeartbeats 10000000
def factor (N : Nat) : Int := if N=9 then 245 else if N=10 then 260 else 250
def testU (N u q e B v s g y : Int) : Bool :=
  let mm := 2*(N+u)+e
  decide (e*v+2*s*u-4*B*u^2<0 ∨ (
    3*N ≤ mm ∧
    (11 ≤ N ∨ (N=9 ∧ u≤1 ∧ 30≤mm) ∨ (N=10 ∧ 40≤mm) ∨ (N=10 ∧ u≤1 ∧ 34≤mm)) ∧
    200*(v+2*u*g)<6*y*q*mm*N*u))

def raw (N h a Z W F U G q : Int) (ok : Bool) :=
  let y := h+1-2*a
  let e := h*(h-1)-2*a
  let B := y*F-6*(h*y+2*a+(N-h)*2*h)
  let Y := y*(G-3*max 2 (h-a)*(h*(h+1)+2*(N-h)*h))
  let g := y*W-B
  let v := (2*N+e)*g+Y-y*(U+Z)
  let s := e*y*W-(2*e+2*N)*B+Y
  decide (0<B) && (decide (4*B*e*v+(max 0 s)^2<0) ||
    (ok && decide (s≤12*B ∧ e*v+6*s-36*B<0) &&
     testU N 1 q e B v s g y && testU N 2 q e B v s g y))

def check (N h a : Nat) : Bool :=
  if 2*a < h*(h-1) then
    raw N h a (cutoff N) (S N N) (S N h) (T N N) (T N h) (factor N) (Tiny.test N h a)
  else true

private theorem tables : (List.range 28).all (fun n =>
    (List.range (n+8)).all (fun j => check (n+9) (j+2) 0 && check (n+9) (j+2) 1)) = true := by
  decide +kernel

theorem covered {N h a : Nat} (hn : 9 ≤ N) (up : N ≤ 36) (hh : 2≤h) (fit : h≤N)
    (small : a≤1) (cap : 2*a < h*(h-1)) :
    raw N h a (cutoff N) (S N N) (S N h) (T N N) (T N h) (factor N) (Tiny.test N h a) = true := by
  have t := List.all_eq_true.mp tables (N-9) (List.mem_range.mpr (by omega))
  have q := List.all_eq_true.mp t (h-2) (List.mem_range.mpr (by omega))
  rw [show N-9+9=N by omega,show h-2+2=h by omega] at q
  have u : check N h a = true := by
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · exact (Bool.and_eq_true _ _ |>.mp q).1
    · exact (Bool.and_eq_true _ _ |>.mp q).2
  rwa [check,ite_eq_left cap] at u

#print axioms covered
end Lollipop.Assembly.Residual
