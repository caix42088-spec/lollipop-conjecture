import TinyScore
import TinyGrid
import SmallSparse
namespace Lollipop.Assembly.Tiny
open Network Local Graph Forest
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
def radius (h a : Rat) := if a = 0 then 2/(h+1) else 2/(h-1)
def row (h M : Rat) := min (h*(h+2)/6) (h*M)
def bonus (m h M : Rat) := 2*m*M-4*M^2+4*row h M
def rate (N m t : Rat) := 2*(N-t)*(m-t)-t^2/4-(N+1)
def margin (N m t B : Rat) :=
  min (2*(N-2)*(m-2)-1-(N+1)-B) (2*(rate N m t-B))
def top (h t a γ : Rat) := max (score (h+1) t a 0 γ) (score (h+1) t a 1 γ)

abbrev OK (N h a Z : Rat) : Prop :=
  let t := N-h
  let m := N+choose h-a
  let γ := reserve m t
  let M := radius h a
  let B := bonus m h M
  let L := min B (rate N m t)
  0<t ∧ 2*t ≤ m+1 ∧ t ≤ m ∧ 4 ≤ m ∧ 0 ≤ M ∧ M ≤ 1 ∧
    0 ≤ L ∧ 0 ≤ margin N m t L ∧
    outwardP N m t + top h t a γ + (B-L)*(t^2*h/(2*(h+1))) < Z+margin N m t L ∧
    (a=1 → outwardP N m t + score (h+1) t a 0 γ < Z)

def checked (N : Nat) : Bool :=
  ((grid[N-8]?).getD []).all fun z =>
    let Z := (Short.target N).value
    decide (OK N z.1 z.2 Z)

theorem pass : (List.range 29).all (fun i => checked (8+i)) = true := by decide +kernel

theorem data {N h a : Nat} (hn : 8 ≤ N) (hs : N ≤ 36) (ok : test N h a=true) :
    OK N h a (Short.target N).value := by
  have e := List.all_eq_true.mp pass (N-8) (List.mem_range.mpr (by omega))
  rw [show 8+(N-8)=N by omega] at e
  have t := List.all_eq_true.mp e (h,a) (List.contains_iff_mem.mp ok)
  exact of_decide_eq_true t

#print axioms data
end Lollipop.Assembly.Tiny

