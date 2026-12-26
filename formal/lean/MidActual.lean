import MidConnect
import MidGrid
import LowerGrid
import Bounded

namespace Lollipop.Lower
open Assembly Network Graph
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {c : Piece (edges A vs)} {i : V} {N : Nat}

theorem certificate (s : Selected g N c i) (hn : 98 ≤ N)
    (up : N < 286) (small : width c < 144) (fit : 144≤N → (N:Rat) < 3*width c) :
    ∃ a b x y : Rat, a ≤ missing c ∧ missing c ≤ b ∧ Choice (width c) b x y ∧
      Data N (width c) a b (Medium.cutoff N) (6*S N N) (6*S N (width c))
        (6*Budget.T N N) (6*Budget.T N (hNat c)) x y := by
  obtain ⟨f,hf⟩ := missing_count s.atom s.positive s.cap
  have wh := width_count s.atom
  have big := s.large
  have lim := s.fit
  have sh : hNat c < 144 := Rat.natCast_lt_natCast.mp (by grind)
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
  obtain ⟨a,b,h₁,h₂,x,y,ch,k⟩ : ∃ a b, a≤f ∧ f≤b ∧ ∃ x y, Choice (hNat c) b x y ∧
      Data N (hNat c) a b (Medium.cutoff N) (Medium.S N N) (Medium.S N (hNat c))
        (Medium.T N N) (Medium.T N (hNat c)) x y := by
    by_cases m : 144 ≤ N
    · have q : N < 3*hNat c := Rat.natCast_lt_natCast.mp (by have := fit m;grind)
      obtain ⟨a,b,l,u,t⟩ := Medium.grid m up sh q cap
      obtain ⟨x,y,ch,k⟩ := Medium.cast_data t
      exact ⟨a,b,l,u,x,y,weaken_choice ch,weaken Rat.natCast_nonneg k⟩
    · obtain ⟨a,b,l,u,t⟩ := grid hn (by omega) sm fi cap
      exact ⟨a,b,l,u,cast_data t⟩
  rw [Medium.path_eq (Nat.le_refl _),Medium.path_eq fi,Medium.tax_eq (Nat.le_refl _),
    Medium.tax_eq fi,← wh] at k
  rw [← wh] at ch
  exact ⟨a,b,x,y,by rw [hf];exact Rat.natCast_le_natCast.mpr h₁,
    by rw [hf];exact Rat.natCast_le_natCast.mpr h₂,ch,k⟩

theorem range_control (s : Selected g N c i) (hn : 98 ≤ N)
    (up : N < 286) (small : width c < 144) (fit : 144≤N → (N:Rat) < 3*width c)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    54*(N:Rat) ≤ 100*width c ∧ 100*width c ≤ 57*(N:Rat) ∧
    (missing c=0 ∨ missing c=1) ∧ ((edges A vs).length:Rat)-N-rank c<3 ∧
    1000*(2*((N:Rat)+rank c)*(S N (N-hNat c:Nat)+Ksum g.con c+((N:Rat)-width c)*Dsum g.con c i) -
      Budget.T N (N-hNat c)-deduction (width c) ((N:Rat)-width c) (delta c) -
      Rank.Near.threshold (N+1)) < 160*(N:Rat)^3 := by
  obtain ⟨a,b,x,y,l,u,ch,k⟩ := certificate s hn up small fit
  obtain ⟨x₁,hx,x₂,hy,_,rc⟩ := s.radius
  obtain ⟨py,cap⟩ := projected s u ch rc hx hy
  have target : (Medium.cutoff N:Rat) ≤ 6*Rank.Near.threshold (N+1) := by
    by_cases big : 144≤N
    · exact Medium.cutoff_le big
    exact cutoff_le hn (by omega)
  have hz : 0 ≤ missing c := by have e := s.cap;unfold missing;grind
  have er : 2*rank c=width c*(width c-1)-2*missing c := by
    unfold missing Assembly.choose;grind
  have wh := width_count s.atom
  have fi : hNat c ≤ N := Rat.natCast_le_natCast.mp (by have := s.fit;grind)
  have weak := s.numeric.weak
  have bound := s.numeric.bound
  rw [← wh] at weak bound
  obtain ⟨miss,lo,hi,sp,gap⟩ := scalar (Rat.natCast_le_natCast.mpr hn) s.large s.fit
    hz l u py rc cap s.cycleK s.cycleD er s.positive s.total (Medium.ps_le s)
    weak target high bound k
  refine ⟨lo,hi,?_,sp,?_⟩
  · obtain ⟨j,eq⟩ := missing_count s.atom s.positive s.cap
    have t : j ≤ 1 := Rat.natCast_le_natCast.mp (by grind)
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> grind
  have p := rank_path fi
  rw [← wh] at p
  have w := rank_tail fi
  change 1000*(2*((N:Rat)+rank c)*(S N N-(S N (width c)-Ksum g.con c-
    ((N:Rat)-width c)*Dsum g.con c i))-Budget.T N N-Rank.Near.threshold (N+1)+
      (Budget.T N (hNat c)-deduction (width c) ((N:Rat)-width c) (delta c))) < _ at gap
  rw [← p,← w]
  grind

#print axioms certificate
#print axioms range_control
end Lollipop.Lower
