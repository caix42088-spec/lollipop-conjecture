import Lower98
import Lower102
import Lower106
import Lower110
import Lower114
import Lower118
import Lower122
import Lower126
import Lower130
import Lower134
import Lower138
import Lower142

/-! Soundness and coverage of the finite tables for 98 ≤ N < 144.
    Row entries are inclusive right endpoints. The checker restarts the
    next interval at the successor of the preceding endpoint. -/
namespace Lollipop.Lower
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

private theorem all_tables : RangeOK 98 144 := by
  have g₁ : RangeOK 98 122 :=
    join (table check98 length98) <| join (table check102 length102) <|
    join (table check106 length106) <| join (table check110 length110) <|
    join (table check114 length114) (table check118 length118)
  have g₂ : RangeOK 122 144 :=
    join (table check122 length122) <| join (table check126 length126) <|
    join (table check130 length130) <| join (table check134 length134) <|
    join (table check138 length138) (table check142 length142)
  intro N h A lo hi s fit cap
  exact (join g₁ g₂) lo hi s fit cap

theorem grid {N h : Nat} (hn : 98 ≤ N) (hi : N < 144) (small : 2 ≤ h)
    (fit : h ≤ N) {A : Nat} (cap : 2*A < h*(h-1)) :
    ∃ a b, a ≤ A ∧ A ≤ b ∧ test N h a b = true :=
  all_tables hn hi fit small cap

#print axioms grid
end Lollipop.Lower