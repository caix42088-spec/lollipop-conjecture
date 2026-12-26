import Statement
import RankCoincide
import RankGraphScore
/- The common graph-level statement and an explicit structural subgoal.
   The reduction below is conditional, not a proof of Localization. -/
namespace Lollipop.Census
open Rank.SmallOrder Graph.PathHit.Correction
set_option maxHeartbeats 2500000

def winner (n : Nat) := (choose (n:Int)).toNat
def second (n : Nat) := runner n (K n)
def deleted (n : Nat) := outside n (K n)
def size : Entry → Nat | .L p | .D p => p
def damaged : Entry → Bool | .L _ => false | .D _ => true
def label (p : Nat) (b : Bool) : Entry := if b then .D p else .L p

def Shape {V : Type} (A : V → V → Bool) (xs : List V) (n : Nat) (i : Entry) :=
  IsModel A xs n (size i) (damaged i)

def Claims (n : Nat) : Prop :=
  Podium n (winner n) (size (second n)) (deleted n) (damaged (second n))
    (actual n (.L (winner n))) (actual n (second n)) (actual n (.D (deleted n)))

/-- The still-required localization only tests graphs at or above a
    *realized* witness. No values of a global maximum occur in it. -/
def Localization (n : Nat) : Prop :=
  ∀ {V : Type} {A : V → V → Bool} {xs : List V} (g : Valid A xs), xs.length = n →
    actual n (.D (deleted n)) ≤ HT g → ∃ i, admitted n i ∧ Shape A xs n i

variable {n : Nat} {V : Type} {A : V → V → Bool} {xs : List V}

theorem actual_model (i : Entry) (ok : damaged i = true → 4 ≤ size i) :
    HT (modelGraph n (size i) (damaged i) ok) = actual n i := by
  cases i with
  | L p => rfl
  | D p => have h : 4 ≤ p := ok rfl
           rw [actual,dite_eq_left h];rfl

theorem allowed {i : Entry} (hi : admitted n i) :
    2 ≤ size i ∧ size i ≤ n ∧ (damaged i = true → 4 ≤ size i ∧ size i < n) := by
  have h := legal hi
  cases i <;> simp [valid,damaged,size] at h ⊢ <;> omega

theorem score_of_shape (hn : 6 ≤ n) (g : Valid A xs) {i : Entry}
    (hi : admitted n i) (iso : Shape A xs n i) : HT g = actual n i := by
  have ok := fun h => ((allowed hi).2.2 h).1
  exact (score_model ok (by omega) g iso).trans (actual_model i ok)

/-- Scores and validity of the three witnesses, globally in n. -/
theorem ordering (hn : 6 ≤ n) :
    admitted n (.L (winner n)) ∧ admitted n (second n) ∧ admitted n (.D (deleted n)) ∧
    actual n (second n) < actual n (.L (winner n)) ∧
    (∀ i, admitted n i → i ≠ .L (winner n) → i ≠ second n →
      actual n i < actual n (second n)) ∧
    (∀ p, admitted n (.D p) → p ≠ deleted n →
      actual n (.D p) < actual n (.D (deleted n))) := by
  have h := actual_ranking n hn
  dsimp only at h
  rw [champion n hn] at h
  exact h

theorem threshold_le (hn : 6 ≤ n) :
    actual n (.D (deleted n)) ≤ actual n (second n) := by
  obtain ⟨_,_,hd,_,rank,_⟩ := ordering hn
  by_cases e : Entry.D (deleted n) = second n
  · rw [e]; exact Rat.le_refl
  · exact Rat.le_of_lt (rank _ hd (by intro h; contradiction) e)

/-- Classifying the graphs above the witness is sufficient for both papers. -/
theorem from_localization (hn : 6 ≤ n) (loc : Localization n) : Claims n := by
  obtain ⟨hw,hs,hd,gap,rank,out⟩ := ordering hn
  have w : 2 ≤ winner n ∧ winner n ≤ n := by simpa [valid] using legal hw
  have d : 4 ≤ deleted n ∧ deleted n < n := by simpa [valid] using legal hd
  obtain ⟨l,r,z⟩ := allowed hs
  refine ⟨⟨w.1,w.2,l,r,z,d⟩,?_,?_,?_,gap,?_⟩
  · exact fun ok => actual_model (.L (winner n)) ok
  · exact fun ok => actual_model (second n) ok
  · exact fun ok => actual_model (.D (deleted n)) ok
  intro W B ys g len
  by_cases high : actual n (.D (deleted n)) ≤ HT g
  · obtain ⟨i,hi,shape⟩ := loc g len high
    have s := score_of_shape hn g hi shape
    constructor
    · by_cases e : i = .L (winner n)
      · subst i; exact .inl ⟨shape,s⟩
      by_cases f : i = second n
      · subst i; exact .inr (.inl ⟨shape,s⟩)
      · exact .inr (.inr (s.symm ▸ rank i hi e f))
    · intro no
      cases i with
      | L p =>
        have l : 2 ≤ p ∧ p ≤ n := by simpa [valid] using legal hi
        exact False.elim (no ⟨p,l.1,l.2,shape⟩)
      | D p =>
        by_cases e : p = deleted n
        · subst p;exact .inl ⟨shape,s⟩
        · exact .inr (s.symm ▸ out p hi e)
  · have h : HT g < actual n (.D (deleted n)) := by grind
    exact ⟨.inr (.inr (by have t := threshold_le hn;grind)),fun _ => .inr h⟩

theorem max_unique (c : Claims n) (g : Valid A xs) (len : xs.length = n) :
    HT g ≤ actual n (.L (winner n)) ∧
      (HT g = actual n (.L (winner n)) ↔ IsModel A xs n (winner n) false) := by
  have west := c.comparison g len
  have gap := c.gap
  have low : HT g ≤ actual n (.L (winner n)) ∧
      (HT g = actual n (.L (winner n)) → IsModel A xs n (winner n) false) := by
    rcases west.1 with ⟨_,_⟩|⟨_,_⟩|_ <;> grind
  refine ⟨low.1, low.2, ?_⟩
  intro h
  have pos : 0 < n := by have a := c.legal;omega
  exact score_model (by simp) pos g h
#print axioms ordering
#print axioms from_localization
#print axioms max_unique
end Lollipop.Census
