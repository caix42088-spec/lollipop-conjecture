import Compact37
import Compact41
import Compact45
import Compact49
import Compact53
import Compact57
import Compact61

/-! Soundness and coverage of the finite tables for 37 ≤ N < 64.
    Row entries are inclusive right endpoints. The checker restarts the
    next interval at the successor of the preceding endpoint. -/
namespace Lollipop.CompactRange
set_option maxHeartbeats 2200000
variable {N h A j l u : Nat}

private def covered (N h A : Nat) :=
  ∃ a, ∃ c : Cell, a ≤ A ∧ A ≤ c.b ∧ test N h a c = true

private theorem row_sound {bs : List Cell} (ok : row N h j bs = true)
    (lo : j ≤ A) (cap : 2*A < h*(h-1)) : covered N h A := by
  induction bs generalizing j with
  | nil =>
    simp only [row,decide_eq_true_eq] at ok
    omega
  | cons b bs ih =>
    simp only [row,Bool.and_eq_true] at ok
    by_cases r : A ≤ b.b
    · exact ⟨j,b,lo,r,ok.1⟩
    exact ih ok.2 (by omega)

private theorem slice_sound {cs : List (List Cell)} (ok : slice N j cs = true)
    (lo : j ≤ h) (small : h ≤ N) (cap : 2*A < h*(h-1)) : covered N h A := by
  induction cs generalizing j with
  | nil =>
    simp only [slice,decide_eq_true_eq] at ok
    omega
  | cons bs cs ih =>
    simp only [slice,Bool.and_eq_true] at ok
    by_cases r : j=h
    · subst j
      exact row_sound ok.1 (Nat.zero_le _) cap
    exact ih ok.2 (by omega)

private def RangeOK (l u : Nat) := ∀ {N h A : Nat}, l ≤ N → N < u → h ≤ N →
  2 ≤ h → 2*A < h*(h-1) → covered N h A

private theorem table {cs : List (List (List Cell))} {m : Nat}
    (ok : sectionOK l cs = true) (size : cs.length = m) : RangeOK l (l+m) := by
  subst m
  intro N h A lo hi small fit cap
  induction cs generalizing l with
  | nil => simp only [List.length_nil] at hi; omega
  | cons bs cs ih =>
    simp only [sectionOK,Bool.and_eq_true] at ok
    simp only [List.length_cons] at hi
    by_cases r : l=N
    · subst l
      exact slice_sound ok.1 (by omega) small cap
    exact ih ok.2 (by omega) (by omega)

private theorem join (a : RangeOK l j) (b : RangeOK j u) : RangeOK l u := by
  intro N h A lo hi small fit cap
  by_cases r : N < j
  · exact a lo r small fit cap
  exact b (by omega) hi small fit cap

private theorem all_tables : RangeOK 37 64 := by
  have g₁ : RangeOK 37 53 :=
    join (table check37 length37) <| join (table check41 length41) <|
    join (table check45 length45) (table check49 length49)
  have g₂ : RangeOK 53 64 :=
    join (table check53 length53) <| join (table check57 length57) (table check61 length61)
  intro N h A lo hi s fit cap
  exact (join g₁ g₂) lo hi s fit cap

theorem grid {N h : Nat} (hn : 37 ≤ N) (hi : N < 64) (small : 2 ≤ h)
    (fit : h ≤ N) {A : Nat} (cap : 2*A < h*(h-1)) :
    ∃ a, ∃ c : Cell, a ≤ A ∧ A ≤ c.b ∧ test N h a c = true :=
  all_tables hn hi fit small cap

#print axioms grid
end Lollipop.CompactRange