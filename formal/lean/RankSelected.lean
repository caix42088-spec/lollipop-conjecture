import AssemblyReduction
import RankLocate

namespace Lollipop.Assembly
open Network Local Graph Blocks Rank.Locate
set_option maxHeartbeats 2300000

theorem rank_tail_nonnegative {N j : Nat} (hj : j ≤ N) : 0 ≤ Budget.T N j := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have le := Rat.natCast_le_natCast.mpr hj
    have x := Rat.natCast_nonneg (a:=j)
    rw [Budget.stepT]
    refine Rat.add_nonneg (ih (by omega)) ?_
    unfold Budget.step
    rw [Rat.min_def]
    split <;> apply Rat.mul_nonneg <;> first | grind | apply Rat.mul_nonneg <;> grind

theorem rank_tail {N j : Nat} (hj : j ≤ N) :
    Budget.T N N-Budget.T N j = Budget.T N (N-j) := by
  have e := Budget.symmetric j (N-j)
  rw [Nat.add_sub_of_le hj] at e
  grind

theorem rank_path {N j : Nat} (hj : j ≤ N) :
    S N N-S N j = S N (N-j:Nat) := by
  have e := congrArg (fun i : Nat => (i:Rat)) (Nat.add_sub_of_le hj)
  have v := sixS N N
  have f := sixS N j
  have g := sixS N (N-j:Nat)
  rw [show ((N-j:Nat):Rat)=(N:Rat)-j by grind] at g ⊢
  grind

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {g : Census.Valid A vs} {N : Nat} {b : Piece (edges A vs)} {i : V} {M : Rat}

/-- Application of (9) with the actual orders, ranks, path budgets, and
    resistance sums. Only the two diameter estimates remain to instantiate. -/
theorem Selected.witness (s : Selected g N b i)
    (big : 144 ≤ width b)
    (high : Exterior.F ((N:Rat)+1) ≤ 6250*Census.HT g)
    (bound : ∀ x ∈ b.ports, ∀ y ∈ b.ports, x ≠ y → resistance g.con x y ≤ M)
    (chord : 2*width b*M ≤ 3*width b+(choose (width b)-rank b))
    (diam : 4*width b*M ≤ 3*(choose (width b)-rank b) ∨ 10*width b*M ≤ 21) :
    Witness N (width b) (choose (width b)-rank b) (rank b)
      (((edges A vs).length:Rat)-N) (S N N) (S N (width b)) (Ksum g.con b) (Dsum g.con b i)
      M (Budget.T N N) (Budget.T N (hNat b)) (deduction (width b) ((N:Rat)-width b) (delta b))
      (Census.HT g) := by
  obtain ⟨kc,dc⟩ := s.caps M bound
  have miss := s.cap
  have h := width_count s.atom
  have fit := s.fit
  have nh : hNat b ≤ N := Rat.natCast_le_natCast.mp (by rw [← h]; exact fit)
  refine ⟨big,fit,by grind,?_,s.positive,s.total,?_,?_,kc,dc,chord,diam,?_,?_,?_ ,high⟩
  · unfold choose; grind
  · have e := sixS N N; grind
  · have e := sixS N (width b); grind
  · have t := rank_tail nh
    have a := rank_tail_nonnegative (show N-hNat b ≤ N by omega)
    have d : 0 ≤ deduction (width b) ((N:Rat)-width b) (delta b) := by
      unfold deduction
      have u := Rat.mul_nonneg (by grind : 0 ≤ (N:Rat)-width b) (by grind : 0 ≤ width b)
      have v := Rat.mul_nonneg (by grind : 0 ≤ width b+1) (by grind : 0 ≤ width b)
      apply Rat.mul_nonneg
      · rw [delta,Rat.max_def]; split <;> grind
      · unfold choose; grind
    grind
  · rw [h]
    exact s.numeric.weak
  · rw [h]
    have z := s.numeric.bound
    unfold Blocks.bound surplus at z
    unfold budget
    grind

#print axioms Selected.witness
end Lollipop.Assembly
