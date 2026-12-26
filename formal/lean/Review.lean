import AllOrders
import ChampionAsymptotic
import PodiumEquality
import Expectation
import RankDensity
import RankLogCount

/-!
End-to-end statements for the two manuscripts. Start with `all_orders`
for attainment and strict comparison, or with `maximum`, `runner_up` and
`best_outside` below for numerical bounds with equality conditions.

`Valid A xs` means symmetric, loop-free, connected, with each vertex
listed exactly once. `IsModel` requires equality of the full adjacency
matrix after permutation. False selects a lollipop and true deletes an
edge of the clique at the attachment vertex.
-/
namespace Lollipop.Census
open Graph Graph.PathHit.Correction Rank.SmallOrder
variable {V : Type} {A : V → V → Bool} {xs : List V} {n : Nat}

/-- Manuscript I, including the value in equation (3). -/
theorem maximum (hn : 6 ≤ n) (g : Valid A xs) (len : xs.length=n) :
    HT g ≤ equation3 n (winner n) ∧
      (HT g = equation3 n (winner n) ↔ IsModel A xs n (winner n) false) :=
  maximum_equation3 hn (all_orders hn) g len

/-- The winner rule in manuscript II gives the same integer as (1). -/
theorem winner_rule (hn : 6 ≤ n) :
    winner n = if 3*K n-3 ≤ R n (K n) then K n+1 else K n := by
  have q := Rank.SmallOrder.champion n hn
  exact (Entry.L.inj q).symm

/-- Manuscript II. Exclude the unique winning isomorphism class. -/
theorem runner_up (hn : 6 ≤ n) (g : Valid A xs) (len : xs.length=n)
    (other : ¬IsModel A xs n (winner n) false) :
    HT g ≤ (val n (second n)).value ∧
      (HT g = (val n (second n)).value ↔ Shape A xs n (second n)) := by
  rw [← actual_eq (legal (ordering hn).2.1)]
  exact second_unique (all_orders hn) g len other

/-- Exclude all lollipops, including the path and the complete graph. -/
theorem best_outside (hn : 6 ≤ n) (g : Valid A xs) (len : xs.length=n)
    (other : ¬IsL A xs n) :
    HT g ≤ (val n (.D (deleted n))).value ∧
      (HT g = (val n (.D (deleted n))).value ↔ IsModel A xs n (deleted n) true) := by
  rw [← actual_eq (legal (ordering hn).2.2.1)]
  exact outside_unique (all_orders hn) g len other

theorem outside_attained (hn : 6 ≤ n) :
    ¬ IsL (model n (deleted n) true) (List.finRange n) n :=
  podium_outside (all_orders hn)

/-- All three values and witnesses, with no hypotheses about competing graphs. -/
theorem both_papers (hn : 6 ≤ n) :
    Podium n (winner n) (size (second n)) (deleted n) (damaged (second n))
      (equation3 n (winner n)) (val n (second n)).value (val n (.D (deleted n))).value := by
  rw [← winner_equation3 hn,← actual_eq (legal (ordering hn).2.1),
    ← actual_eq (legal (ordering hn).2.2.1)]
  exact all_orders hn

/-- The cubic gap concerns the best graph outside the entire family. -/
theorem gap_formula (hn : 6 ≤ n) :
    Rank.Gap.gap n = equation3 n (winner n) - (val n (.D (deleted n))).value := by
  rw [Rank.Gap.gap,Rank.SmallOrder.champion n hn,← winner_equation3 hn,
    ← actual_eq (legal (ordering hn).2.2.1)]
  rfl

/-- The quantitative stability theorem implies the sequence version
    as soon as the normalized shortfall tends to zero. -/
theorem eventual_lollipop {W : Nat → Type} {B : (k : Nat) → W k → W k → Bool}
    {vs : (k : Nat) → List (W k)}
    (g : ∀ k, Valid (B k) (vs k)) (len : ∀ k, (vs k).length=k)
    (small : ∀ ε : Rat, 0 < ε → ∃ k₀, ∀ k ≥ k₀,
      equation3 k (winner k) - HT (g k) ≤ ε*(k:Rat)^3) :
    ∃ k₀, ∀ k ≥ k₀, IsL (B k) (vs k) k := by
  obtain ⟨k₀,e⟩ := small (1/8) (by decide +kernel)
  refine ⟨k₀+287,?_⟩
  intro k hk
  apply stability (by omega) (g k) (len k)
  rw [winner_equation3 (by omega)]
  have := e k (by omega)
  grind

#print axioms all_orders
#print axioms both_papers
#print axioms maximum
#print axioms winner_rule
#print axioms runner_up
#print axioms best_outside
#print axioms outside_attained
#print axioms order6
#print axioms order7
#print axioms order8
#print axioms HT_L
#print axioms HT_D
#print axioms WalkLaw.expectation
#print axioms WalkLaw.eventual_hit
#print axioms Expansion.constants
#print axioms Expansion.enclosure
#print axioms Expansion.two_terms
#print axioms gap_formula
#print axioms Rank.Gap.gap_estimate
#print axioms Rank.Phase.natural_density
#print axioms Rank.Rare.runner_orbits
#print axioms Rank.Rare.disjoint
#print axioms Rank.Rare.unbounded
#print axioms Rank.Rare.density_zero
#print axioms Rank.Rare.log_count
#print axioms stability
#print axioms eventual_lollipop

end Lollipop.Census
