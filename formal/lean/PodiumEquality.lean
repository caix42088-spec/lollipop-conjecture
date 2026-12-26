/-
  Extract the equality conditions from the graph-level comparison.
  The second-place bound holds on deleting just the winning class.
  The outside bound holds on deleting the whole lollipop family.
-/
import Global
namespace Lollipop.Census
open Rank.SmallOrder Graph.PathHit.Correction
variable {V : Type} {A : V → V → Bool} {xs : List V} {n : Nat}

theorem second_iff (c : Claims n) (g : Valid A xs) (len : xs.length=n) :
    HT g = actual n (second n) ↔ Shape A xs n (second n) := by
  constructor
  · intro eq
    have gap := c.gap
    rcases (c.comparison g len).1 with ⟨_,h⟩ | ⟨hm,_⟩ | h
    · grind
    · exact hm
    · grind
  · intro hm
    have l := c.legal
    have ok : damaged (second n) = true → 4 ≤ size (second n) := fun h => (l.2.2.2.2.1 h).1
    exact (score_model ok (by omega) g hm).trans (c.runner ok)

theorem second_unique (c : Claims n) (g : Valid A xs) (len : xs.length=n)
    (other : ¬IsModel A xs n (winner n) false) :
    HT g ≤ actual n (second n) ∧ (HT g = actual n (second n) ↔ Shape A xs n (second n)) := by
  refine ⟨?_,second_iff c g len⟩
  rcases (c.comparison g len).1 with ⟨hm,_⟩ | ⟨_,h⟩ | h
  · exact False.elim (other hm)
  · rw [h]; exact Rat.le_refl
  · exact Rat.le_of_lt h

theorem outside_iff (c : Claims n) (g : Valid A xs) (len : xs.length=n) :
    (¬IsL A xs n ∧ HT g = actual n (.D (deleted n))) ↔ IsModel A xs n (deleted n) true := by
  constructor
  · rintro ⟨no,eq⟩
    rcases (c.comparison g len).2 no with ⟨hm,_⟩|h
    · exact hm
    · grind
  · intro hm
    have l : 4 ≤ deleted n ∧ deleted n < n := c.legal.2.2.2.2.2
    have ok : true = true → 4 ≤ deleted n := fun _ => l.1
    exact ⟨deleted_separate (by omega) l.1 g hm,(score_model ok (by omega) g hm).trans (c.outside ok)⟩

theorem outside_unique (c : Claims n) (g : Valid A xs) (len : xs.length=n)
    (other : ¬IsL A xs n) :
    HT g ≤ actual n (.D (deleted n)) ∧
      (HT g = actual n (.D (deleted n)) ↔ IsModel A xs n (deleted n) true) := by
  refine ⟨?_,fun e => (outside_iff c g len).mp ⟨other,e⟩,
      fun iso => ((outside_iff c g len).mpr iso).2⟩
  rcases (c.comparison g len).2 other with ⟨_,h⟩|h
  · rw [h]; exact Rat.le_refl
  · exact Rat.le_of_lt h

#print axioms second_iff
#print axioms second_unique
#print axioms outside_iff
#print axioms outside_unique
end Lollipop.Census
