import PrecisePath
import PreciseAlgebra
import PreciseGrid

/-! From a genuine selected block to the finite list of remaining parameters. -/
namespace Lollipop.PreciseGrid
open Assembly Network Graph
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {c : Piece (edges A vs)} {i : V} {N f : Nat}

theorem survives (pr : Precise g N c i) (hn : 8 ≤ N) (up : N ≤ 36)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) (hf : missing c=(f:Rat)) :
    Survives N (hNat c) f := by
  have s := pr.selected
  have t := cutoff_le hn up
  have target : (Medium.cutoff N:Rat) ≤ 6*Census.HT g := by grind
  obtain ⟨x₁,hx,x₂,hy,_,rc⟩ := s.radius
  have hz : 0 ≤ missing c := by have e := s.cap;unfold missing;grind
  have er : 2*rank c=width c*(width c-1)-2*missing c := by
    unfold missing Assembly.choose;grind
  have wh := width_count s.atom
  have fi : hNat c ≤ N := Rat.natCast_le_natCast.mp (by have := s.fit;grind)
  constructor
  · intro a cell aa ab good test
    have v := cast_good good
    have w := cast_coarse fi test
    rw [← wh] at v w
    have l : (a:Rat) ≤ missing c := by rw [hf];exact Rat.natCast_le_natCast.mpr aa
    have r : missing c ≤ (cell.b:Rat) := by rw [hf];exact Rat.natCast_le_natCast.mpr ab
    obtain ⟨py,cap⟩ := CompactRange.projected s r v rc hx hy
    have weak := s.numeric.weak
    have bound := s.numeric.bound
    rw [← wh] at weak bound
    exact broad s.large s.fit hz l r rc py cap s.cycleK s.cycleD er s.positive s.total
      (Medium.ps_le s) weak target bound w
  · intro cell K D p q good test
    have v := cast_good good
    have w := cast_fine fi test
    rw [← wh,← hf] at v w
    obtain ⟨py,cap⟩ := CompactRange.projected s Rat.le_refl v rc hx hy
    refine sharp s.large s.fit py cap rc s.cycleK s.cycleD er s.positive s.total target ?_ w
    intro k d a lk ld ak ad
    have u := pr.improved k d a lk ld ak ad
    dsimp only at u
    rw [P_exact,wh,P_exact,← wh] at u
    rw [show (N:Rat)+(((edges A vs).length:Rat)-N) = ((edges A vs).length:Rat) by grind]
    exact u

theorem range_control (pr : Precise g N c i) (hn : 8 ≤ N) (up : N ≤ 36)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ f : Nat, missing c=(f:Rat) ∧ live N (hNat c) f = true := by
  have s := pr.selected
  obtain ⟨f,hf⟩ := missing_count s.atom s.positive s.cap
  have wh := width_count s.atom
  have big := s.large
  have lim := s.fit
  have sm : 2 ≤ hNat c := Rat.natCast_le_natCast.mp (by grind)
  have fi : hNat c ≤ N := Rat.natCast_le_natCast.mp (by grind)
  have cap : 2*f < hNat c*(hNat c-1) := by
    have e := congrArg (fun j : Nat => (j:Rat)) (show hNat c-1+1=hNat c by omega)
    have d : ((hNat c-1:Nat):Rat)=(hNat c:Rat)-1 := by grind
    apply Rat.natCast_lt_natCast.mp
    have p := s.positive
    unfold missing Assembly.choose at hf
    rw [Rat.natCast_mul,Rat.natCast_mul,d,← wh]
    grind
  exact ⟨f,hf,checked hn up sm fi cap (survives pr hn up high hf)⟩

theorem split_live {h : Nat} (l : live N h f = true) :
    (f ≤ 1 ∧ Tiny.test N h f = true) ∨
    (N ≤ 31 ∧ 4 ≤ h ∧ 2 ≤ f ∧ hard N h f = true) := by
  unfold live at l
  split at l
  · exact .inl ⟨by omega,l⟩
  have e := l
  simp only [hard, Bool.and_eq_true,decide_eq_true_eq] at e
  exact .inr ⟨e.1.1,e.1.2,by omega,l⟩

#print axioms range_control
#print axioms split_live
end Lollipop.PreciseGrid