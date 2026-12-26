import RecPay
import RecJoin

/-! The checked resistance and representative inequalities leave 35 triples.
    Only three of them can have nonzero cycle rank outside the block. -/
namespace Lollipop.RecSpec
open Assembly Graph Network
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {c : Piece (edges A vs)} {i : V} {N f : Nat}

theorem range_control (drop : Deletion V numbers.table)
    (pr : Precise g N c i) (hn : 8 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (hf : missing c=(f:Rat)) (two : 2 ≤ f) (hard : PreciseGrid.hard N (hNat c) f = true) :
    small N (hNat c) f = true ∧
    (((edges A vs).length:Rat)-N = rank c ∨
     (((edges A vs).length:Rat)-N = rank c+1 ∧ exception N (hNat c) f = true)) := by
  have s := pr.selected
  have wh := width_count s.atom
  have fi : hNat c ≤ N := Rat.natCast_le_natCast.mp (by have := s.fit;grind)
  obtain ⟨hh,hi,test⟩ := checked_bound hn fi hard
  have u := block valid_numbers drop g.con (simple_edges g) c (by omega : 2 ≤ hNat c) hi wh hf s.atom
  have up : N ≤ 36 := by
    simp only [PreciseGrid.hard,Bool.and_eq_true,decide_eq_true_eq] at hard
    omega
  have t := PreciseGrid.cutoff_le hn up
  have target : (Medium.cutoff N:Rat) ≤ 6*Census.HT g := by grind
  have er : 2*rank c=(hNat c:Rat)*((hNat c:Rat)-1)-2*f := by
    unfold missing Assembly.choose at hf
    grind
  have pos := Rat.natCast_pos.mpr (show 0<f by omega)
  have ph := Rat.natCast_pos.mpr (show 0<hNat c by omega)
  have gap : ((edges A vs).length:Rat)-N-rank c < floorU N (hNat c) f := by
    refine residual_limit pos ph er s.positive target ?_ test
    intro ck cd
    rw [← wh,← hf] at ck
    rw [← wh] at cd
    have z := pr.improved _ _ (by rw [hf];exact pos) u.kir (u.row i s.root) ck cd
    dsimp only at z
    rw [P_exact,wh,P_exact,hf, show delta c = max 2 ((hNat c:Rat)-f) by
      change max 2 (width c-missing c) = _
      rw [wh,hf]] at z
    rw [show (N:Rat)+(((edges A vs).length:Rat)-N) = ((edges A vs).length:Rat) by grind]
    exact z
  have l := s.total
  obtain ⟨j,hj⟩ := s.integer
  have first : small N (hNat c) f = true := by
    unfold floorU at gap
    split at gap
    · assumption
    grind
  refine ⟨first,?_⟩
  have lt : (edges A vs).length < N+j+floorU N (hNat c) f :=
    Rat.natCast_lt_natCast.mp (by grind)
  have lo : N+j ≤ (edges A vs).length := Rat.natCast_le_natCast.mp (by grind)
  unfold floorU at lt
  rw [ite_eq_left first] at lt
  by_cases eq : (edges A vs).length = N+j
  · left; rw [eq];grind
  split at lt
  · right
    rw [show (edges A vs).length=N+j+1 by omega]
    exact ⟨by grind, by assumption⟩
  omega

#print axioms range_control
end Lollipop.RecSpec