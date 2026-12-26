import Precise8
import Precise9
import Precise10
import Precise11
import Precise12
import Precise13
import Precise14
import Precise15
import Precise16
import Precise17
import Precise18
import Precise19
import Precise20
import Precise21
import Precise22
import Precise23
import Precise24
import Precise25
import Precise26
import Precise27
import Precise28
import Precise29
import Precise30
import Precise31
import Precise32
import Precise33
import Precise34
import Precise35
import Precise36

namespace Lollipop.PreciseGrid
open CompactRange (good Cell)
open Medium (S T cutoff)
set_option maxHeartbeats 2200000
variable {N h A j : Nat}

structure Survives (N h A : Nat) : Prop where
  broad : ∀ (a : Nat) (c : Cell), a ≤ A → A ≤ c.b →
    good h c.b c.x c.y c.k c.d = true →
    coarse N h a c.b (S N N) (S N h) (T N N) (T N h) (cutoff N) c.x c.y = true → False
  sharp : ∀ (c : Cell) (K D p q : Nat), good h A c.x c.y c.k c.d = true →
    fine N h A (S N N) (S N h) (T N N) (T N h) (cutoff N) c.x c.y K D p q = true → False

private theorem row_sound {cs : List Cut} (ok : row N h j cs = true)
    (lo : j ≤ A) (cap : 2*A < h*(h-1)) (s : Survives N h A) : live N h A = true := by
  induction cs generalizing j with
  | nil =>
    simp only [row,decide_eq_true_eq] at ok
    omega
  | cons cut cs ih =>
    cases cut with
    | stay =>
      simp only [row,Bool.and_eq_true] at ok
      by_cases e : j=A
      · subst j; exact ok.1
      exact ih ok.2 (by omega)
    | coarse c =>
      simp only [row,Bool.and_eq_true] at ok
      by_cases t : A ≤ c.b
      · exact False.elim (s.broad j c lo t ok.1.1 ok.1.2)
      exact ih ok.2 (by omega)
    | fine c K D p q =>
      simp only [row,Bool.and_eq_true] at ok
      by_cases e : j=A
      · subst j
        exact False.elim (s.sharp c K D p q ok.1.1 ok.1.2)
      exact ih ok.2 (by omega)

private theorem slice_sound {cs : List (List Cut)} (ok : slice N j cs = true)
    (lo : j ≤ h) (fit : h ≤ N) (cap : 2*A < h*(h-1)) (s : Survives N h A) : live N h A = true := by
  induction cs generalizing j with
  | nil =>
    simp only [slice,decide_eq_true_eq] at ok
    omega
  | cons bs cs ih =>
    simp only [slice,Bool.and_eq_true] at ok
    by_cases r : j=h
    · subst j
      exact row_sound ok.1 (Nat.zero_le _) cap s
    exact ih ok.2 (by omega)

theorem checked (hn : 8 ≤ N) (hi : N ≤ 36) (hh : 2 ≤ h)
    (fit : h ≤ N) (cap : 2*A < h*(h-1)) (s : Survives N h A) : live N h A = true := by
  have opts : N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 ∨ N = 31 ∨ N = 32 ∨ N = 33 ∨ N = 34 ∨ N = 35 ∨ N = 36 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice_sound check8 hh fit cap s
  · exact slice_sound check9 hh fit cap s
  · exact slice_sound check10 hh fit cap s
  · exact slice_sound check11 hh fit cap s
  · exact slice_sound check12 hh fit cap s
  · exact slice_sound check13 hh fit cap s
  · exact slice_sound check14 hh fit cap s
  · exact slice_sound check15 hh fit cap s
  · exact slice_sound check16 hh fit cap s
  · exact slice_sound check17 hh fit cap s
  · exact slice_sound check18 hh fit cap s
  · exact slice_sound check19 hh fit cap s
  · exact slice_sound check20 hh fit cap s
  · exact slice_sound check21 hh fit cap s
  · exact slice_sound check22 hh fit cap s
  · exact slice_sound check23 hh fit cap s
  · exact slice_sound check24 hh fit cap s
  · exact slice_sound check25 hh fit cap s
  · exact slice_sound check26 hh fit cap s
  · exact slice_sound check27 hh fit cap s
  · exact slice_sound check28 hh fit cap s
  · exact slice_sound check29 hh fit cap s
  · exact slice_sound check30 hh fit cap s
  · exact slice_sound check31 hh fit cap s
  · exact slice_sound check32 hh fit cap s
  · exact slice_sound check33 hh fit cap s
  · exact slice_sound check34 hh fit cap s
  · exact slice_sound check35 hh fit cap s
  · exact slice_sound check36 hh fit cap s

#print axioms checked
end Lollipop.PreciseGrid