import Shorter64
import Shorter68
import Shorter72
import Shorter76
import Shorter80
import Shorter84
import Shorter88
import Shorter92
import Shorter96

/-! Soundness and coverage of the finite tables for 64 ≤ N < 98.
    Row entries are inclusive right endpoints. The checker restarts the
    next interval at the successor of the preceding endpoint. -/
namespace Lollipop.Shorter
set_option maxHeartbeats 2200000
variable {N h A j l u : Nat}

private def covered (N h A : Nat) :=
  ∃ a b, a ≤ A ∧ A ≤ b ∧ test N h a b = true

private theorem row_sound {bs : List Nat} (ok : row N h j bs = true)
    (lo : j ≤ A) (cap : 2*A < h*(h-1)) : covered N h A := by
  induction bs generalizing j with
  | nil =>
    simp only [row,decide_eq_true_eq] at ok
    omega
  | cons b bs ih =>
    simp only [row,Bool.and_eq_true] at ok
    by_cases r : A ≤ b
    · exact ⟨j,b,lo,r,ok.1⟩
    exact ih ok.2 (by omega)

private theorem slice_sound {cs : List (List Nat)} (ok : slice N j cs = true)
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

private theorem table {cs : List (List (List Nat))} {m : Nat}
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

private theorem all_tables : RangeOK 64 98 := by
  have g₁ : RangeOK 64 84 :=
    join (table check64 length64) <| join (table check68 length68) <|
    join (table check72 length72) <| join (table check76 length76) (table check80 length80)
  have g₂ : RangeOK 84 98 :=
    join (table check84 length84) <| join (table check88 length88) <|
    join (table check92 length92) (table check96 length96)
  intro N h A lo hi s fit cap
  exact (join g₁ g₂) lo hi s fit cap

theorem grid {N h : Nat} (hn : 64 ≤ N) (hi : N < 98) (small : 2 ≤ h)
    (fit : h ≤ N) {A : Nat} (cap : 2*A < h*(h-1)) :
    ∃ a b, a ≤ A ∧ A ≤ b ∧ test N h a b = true :=
  all_tables hn hi fit small cap

#print axioms grid
end Lollipop.Shorter