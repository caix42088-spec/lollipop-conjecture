/-
  Exclusion of a representative of width at most N/3 from n=145 on.
  The bound uses the same canonical HT as the finite census.
-/
import AssemblyLarge
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2200000

theorem T_nonnegative (N j : Nat) (fit : j ≤ N) : 0 ≤ Budget.T N j := by
  induction j with
  | zero => rw [Budget.T]; exact Rat.le_refl
  | succ j ih =>
    have nn := Rat.natCast_nonneg (a:=j)
    have le := Rat.natCast_le_natCast.mpr fit
    rw [Budget.T]
    apply Rat.add_nonneg (ih (by omega))
    unfold Budget.step
    apply Rat.mul_nonneg
    · apply Rat.mul_nonneg
      · rw [Rat.min_def]; split <;> grind
      · grind
    · grind

theorem T_mono {N j : Nat} (fit : j ≤ N) : Budget.T N j ≤ Budget.T N N := by
  have eq := Budget.symmetric j (N-j)
  rw [Nat.add_sub_of_le fit] at eq
  have := T_nonnegative N (N-j) (by omega)
  grind

private theorem tail_scale {N H : Rat} (pos : 0 < N)
    (h : 3*N*(H-2*N*S N N) ≤ 2*(S N N)^2) :
    54*H ≤ 18*((N+1)-1)*((N+1)^3-(N+1)) + ((N+1)-1)*(N+1)^2*(N+1+1)^2 := by
  apply Rat.le_of_mul_le_mul_left _ pos
  unfold S s6 at h
  grind

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V} {g : Census.Valid A vs}
  {b : Piece (edges A vs)} {i : V} {N : Nat}

theorem Selected.tail_envelope (s : Selected g N b i) (h : 3*width b ≤ N) :
    3*(N:Rat)*(Census.HT g-2*N*S N N) ≤ 2*(S N N)^2 := by
  have pos : 0 < (N:Rat) := by have := s.large; grind
  have l := s.long_tail h
  rw [width_count s.atom] at l
  have bound := s.numeric.bound
  unfold Blocks.bound at bound
  have weak := s.numeric.weak
  have nn := Rat.le_trans (Rat.le_of_lt s.positive) s.total
  apply Reduction.tail_envelope pos s.positive (T_nonnegative N N (Nat.le_refl _)) nn weak l
  grind

theorem Selected.tail_excluded (s : Selected g N b i) (large : 144 ≤ N)
    (high : Exterior.F ((N:Rat)+1) ≤ 6250*Census.HT g) : (N:Rat) < 3*width b := by
  have size := Rat.natCast_le_natCast.mpr large
  have t := Exterior.tail_target (show 145 ≤ (N:Rat)+1 by grind)
  apply Classical.byContradiction
  intro bad
  have h := tail_scale (show 0 < (N:Rat) by grind) (s.tail_envelope (by grind))
  grind

theorem Selected.wide (s : Selected g N b i) (large : 429 ≤ N)
    (high : Exterior.F ((N:Rat)+1) ≤ 6250*Census.HT g) : 144 ≤ width b := by
  have h := s.tail_excluded (by omega) high
  rw [width_count s.atom] at h ⊢
  have q : N < 3*hNat b := by
    apply Rat.natCast_lt_natCast.mp
    grind
  have := Rat.natCast_le_natCast.mpr (show 144 ≤ hNat b by omega)
  grind

#print axioms Lollipop.Assembly.Selected.tail_envelope
#print axioms Lollipop.Assembly.Selected.tail_excluded
#print axioms Lollipop.Assembly.Selected.wide
end Lollipop.Assembly
