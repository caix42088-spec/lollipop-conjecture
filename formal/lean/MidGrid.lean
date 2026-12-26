import Mid144
import Mid148
import Mid152
import Mid156
import Mid160
import Mid164
import Mid168
import Mid172
import Mid176
import Mid180
import Mid184
import Mid188
import Mid192
import Mid196
import Mid200
import Mid204
import Mid208
import Mid212
import Mid216
import Mid220
import Mid224
import Mid228
import Mid232
import Mid236
import Mid240
import Mid244
import Mid248
import Mid252
import Mid256
import Mid260
import Mid264
import Mid268
import Mid272
import Mid276
import Mid280
import Mid284

/-! Soundness and coverage of the finite tables for 144 ≤ N < 286.
    Row entries are inclusive right endpoints. The checker restarts the
    next interval at the successor of the preceding endpoint. -/
namespace Lollipop.Medium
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
    (lo : j ≤ h) (small : h < 144) (cap : 2*A < h*(h-1)) : covered N h A := by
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

private def RangeOK (l u : Nat) := ∀ {N h A : Nat}, l ≤ N → N < u → h < 144 →
  N < 3*h → 2*A < h*(h-1) → covered N h A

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

private theorem all_tables : RangeOK 144 286 := by
  have g₁ : RangeOK 144 168 :=
    join (table check144 length144) <| join (table check148 length148) <|
    join (table check152 length152) <| join (table check156 length156) <|
    join (table check160 length160) (table check164 length164)
  have g₂ : RangeOK 168 192 :=
    join (table check168 length168) <| join (table check172 length172) <|
    join (table check176 length176) <| join (table check180 length180) <|
    join (table check184 length184) (table check188 length188)
  have g₃ : RangeOK 192 216 :=
    join (table check192 length192) <| join (table check196 length196) <|
    join (table check200 length200) <| join (table check204 length204) <|
    join (table check208 length208) (table check212 length212)
  have g₄ : RangeOK 216 240 :=
    join (table check216 length216) <| join (table check220 length220) <|
    join (table check224 length224) <| join (table check228 length228) <|
    join (table check232 length232) (table check236 length236)
  have g₅ : RangeOK 240 264 :=
    join (table check240 length240) <| join (table check244 length244) <|
    join (table check248 length248) <| join (table check252 length252) <|
    join (table check256 length256) (table check260 length260)
  have g₆ : RangeOK 264 286 :=
    join (table check264 length264) <| join (table check268 length268) <|
    join (table check272 length272) <| join (table check276 length276) <|
    join (table check280 length280) (table check284 length284)
  intro N h A lo hi s fit cap
  exact (join g₁ (join g₂ (join g₃ (join g₄ (join g₅ g₆))))) lo hi s fit cap

theorem grid {N h : Nat} (hn : 144 ≤ N) (hi : N < 286) (small : h < 144)
    (fit : N < 3*h) {A : Nat} (cap : 2*A < h*(h-1)) :
    ∃ a b, a ≤ A ∧ A ≤ b ∧ test N h a b = true :=
  all_tables hn hi small fit cap

#print axioms grid
end Lollipop.Medium