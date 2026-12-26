import Review
import FirstHitSeries

/-!
Public entry point. This file starts with the distribution of the first
arrival time. The quantitative scores use only closed rational arithmetic
and the integer square root in Rank.SmallOrder.K.
-/
namespace Lollipop.Census
open Local WalkLaw Rank.SmallOrder Graph.PathHit.Correction
variable {V : Type} {A : V → V → Bool} {xs : List V} {n : Nat}

theorem localization_all (hn : 6 ≤ n) : Localization n := by
  by_cases h : 9 ≤ n
  · exact localized h
  rcases (show n=6 ∨ n=7 ∨ n=8 by omega) with rfl|rfl|rfl
  · exact loc6
  · exact loc7
  exact loc8

/-- Three scores computed from integer parameters alone. Here the
    third quantity ranks the complement of the entire lollipop family. -/
theorem explicit_ranking (hn : 6 ≤ n) :
    let w := if 3*K n-3 ≤ R n (K n) then K n+1 else K n
    let s := runner n (K n)
    let d := outside n (K n)
    Podium n w (size s) d (damaged s)
      (equation3 n w) (val n s).value (val n (.D d)).value := by
  have p := both_papers hn
  rw [winner_rule hn] at p
  exact p

variable [DecidableEq V]

/-- H is the first moment of the hitting-time distribution. -/
def Expected (A : V → V → Bool) (xs : List V) (H : V → V → Rat) : Prop :=
  ∀ i t, ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k ≥ K,
    -ε < firstMoment A xs t k i - H i t ∧ firstMoment A xs t k i - H i t < ε

theorem expected_time (g : Valid A xs) : Expected A xs (time g) := by
  intro i t ε h
  obtain ⟨K,b⟩ := first_moment g t ε h
  exact ⟨K,fun k hk => by have := b k hk i;grind⟩

theorem expectation_unique (g : Valid A xs) {H : V → V → Rat} (lim : Expected A xs H) :
    H = time g := by
  funext i t
  have abs (ε : Rat) (h : 0<ε) : -2*ε < H i t-time g i t ∧ H i t-time g i t < 2*ε := by
    obtain ⟨l,p⟩ := lim i t ε h
    obtain ⟨r,q⟩ := expected_time g i t ε h
    have := p (l+r) (by omega)
    have := q (l+r) (by omega)
    grind
  by_cases lo : H i t < time g i t
  · have := abs ((time g i t-H i t)/2) (by grind);grind
  by_cases hi : time g i t < H i t
  · have := abs ((H i t-time g i t)/2) (by grind);grind
  grind

/-- For every valid graph, the limiting hitting-time table exists,
    is unique, and the actual unordered-pair index has all three stated
    bounds with exact equality conditions. -/
theorem from_first_arrivals (hn : 6 ≤ n) (g : Valid A xs) (len : xs.length=n) :
    (∃ H, Expected A xs H ∧ ∀ J, Expected A xs J → J=H) ∧
    ∀ H, Expected A xs H →
      let score := pairs (fun i j => max (H i j) (H j i)) xs
      (score ≤ equation3 n (winner n) ∧
        (score = equation3 n (winner n) ↔ IsModel A xs n (winner n) false)) ∧
      (¬IsModel A xs n (winner n) false →
        score ≤ (val n (second n)).value ∧
        (score = (val n (second n)).value ↔ Shape A xs n (second n))) ∧
      (¬IsL A xs n →
        score ≤ (val n (.D (deleted n))).value ∧
        (score = (val n (.D (deleted n))).value ↔ IsModel A xs n (deleted n) true)) := by
  refine ⟨⟨time g,expected_time g,fun _ => expectation_unique g⟩,?_⟩
  intro H e
  rw [expectation_unique g e]
  exact ⟨maximum hn g len,runner_up hn g len,best_outside hn g len⟩

#print axioms localization_all
#print axioms explicit_ranking
#print axioms expected_time
#print axioms expectation_unique
#print axioms from_first_arrivals
end Lollipop.Census
