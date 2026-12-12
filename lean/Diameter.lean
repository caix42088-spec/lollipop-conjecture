/-
  Scalar estimates for the resistance diameter. This module proves the
  implications of the chord count and of the small-cut flow construction.
  The graph-theoretic existence statements are in Sections 5 and 7.
-/
import Init
namespace Lollipop.Diameter
set_option maxHeartbeats 3000000

/-- Number of edges allowed by the two arcs of a shortest terminal cycle,
    and resistance at most one quarter of that cycle's length. -/
theorem chords {p c e A M : Rat} (hp : 3 ≤ p) (hc : c ≤ p)
    (edges : 2*e ≤ (p-c)*(p-c-1)+12*(p-c)+6*c-12)
    (deficit : 2*A=p*(p-1)-2*e) (ha : 0 ≤ A) (rm : 4*M ≤ c) :
    2*(p-1)*M ≤ 3*(p-1)+A := by
  have pos : 0 ≤ p-1 := by grind
  have r := Rat.mul_le_mul_of_nonneg_left rm pos
  by_cases cs : c ≤ 6
  · have up := Rat.mul_le_mul_of_nonneg_left cs pos
    grind
  · have w := Rat.mul_nonneg (show 0 ≤ p-c by grind) (show 0 ≤ c-6 by grind)
    grind

theorem cycle_average {c p : Rat} (cc : 0 ≤ c) (h : c ≤ p) :
    2*(c^2-1)+3*(p-c)*c ≤ 2*(p^2-1) := by
  have := Rat.mul_nonneg (show 0 ≤ p-c by grind) (show 0 ≤ 2*p-c by grind)
  grind

/-- The absolute weighted row bound d+min(k,2A/d) ≤ k+2A/k. -/
theorem row_bound {A d k r : Rat} (hk : d ≤ k)
    (u : r ≤ d+k) (v : d*(r-d) ≤ 2*A) : k*(r-k) ≤ 2*A := by
  have w := Rat.mul_nonneg (show 0 ≤ k-d by grind) (show 0 ≤ d+k-r by grind)
  grind

theorem at_most_eight {h A : Rat} (hh : 144 ≤ h) (ha : A ≤ 6*h)
    (nine : 45*h-216 ≤ 6*A) : False := by
  grind

/-- Remaining core order q=h+1-s, complement degree bound k=5h/6-s.
    The row estimate implies its spectral gap exceeds nine. -/
theorem gap {h s A k lam : Rat}
    (hh : 144 ≤ h) (hs : s ≤ 8) (ha : A ≤ 6*h) (hk : 6*k=5*h-6*s)
    (hl : k*(lam-k) ≤ 2*A) : 9 < h+1-s-lam := by
  have a := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h-144 by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 8-s by grind) (show 0 ≤ h-48 by grind)
  have c : 12*h < k*(h+1-s-k-9) := by
    have hk' : k*(h+1-s-k-9)*36=(5*h-6*s)*(h-48) := by grind
    grind
  have order : lam-k < h+1-s-k-9 := by
    apply Rat.lt_of_mul_lt_mul_left _ (show 0 ≤ k by grind)
    grind
  grind

/-- At most s+2 edges with current 1/2, plus internal energy at most 2/9. -/
theorem outside_many {h s A M : Rat} (hh : 144 ≤ h) (lo : 2 ≤ s) (hi : s ≤ 8)
    (missing : 5*h*s-3*s*(s-1) ≤ 6*A)
    (energy : 36*M ≤ 9*s+26) : 4*h*M ≤ 3*A := by
  have bound := Rat.mul_le_mul_of_nonneg_left energy (show 0 ≤ h by grind)
  have t := Rat.mul_nonneg (show 0 ≤ s-2 by grind) (show 0 ≤ h-s-1 by grind)
  grind

theorem outside_few {h A M : Rat} (hh : 144 ≤ h) (lo : h-3 ≤ A)
    (energy : 18*M ≤ 13) : 4*h*M ≤ 3*A := by
  have := Rat.mul_le_mul_of_nonneg_left energy (show 0 ≤ h by grind)
  grind

/-- All the estimates sufficient for Lemma 4, in a single interface. -/
structure Facts (h A M : Rat) : Prop where
  size : 144 ≤ h
  count : 0 ≤ A
  chord : 2*h*M ≤ 3*h+A
  dense : A < h → (h-A)*M ≤ 2
  middle : h-3 ≤ A → A ≤ 6*h →
    (18*M ≤ 13) ∨
    ∃ s : Rat, 2 ≤ s ∧ s ≤ 8 ∧ 5*h*s-3*s*(s-1) ≤ 6*A ∧ 36*M ≤ 9*s+26

theorem main {h A M : Rat} (b : Facts h A M) (lo : 3 ≤ A) : 4*h*M ≤ 3*A := by
  obtain ⟨hh,ha,chord,dense,mid⟩ := b
  by_cases small : A ≤ h-3
  · have d := dense (by grind)
    have q := Rat.mul_nonneg (show 0 ≤ A-3 by grind) (show 0 ≤ h-3-A by grind)
    have qs := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ h by grind)
    apply Rat.le_of_mul_le_mul_left _ (show 0 < h-A by grind)
    grind
  · by_cases large : 6*h ≤ A
    · grind
    · rcases mid (by grind) (by grind) with hm|⟨s,sl,sh,missing,energy⟩
      · exact outside_few hh (by grind) hm
      · exact outside_many hh sl sh missing energy

theorem tiny {h A M : Rat} (b : Facts h A M) (hi : A ≤ 2) : 10*h*M ≤ 21 := by
  obtain ⟨hh,ha,chord,dense,mid⟩ := b
  have d := dense (by grind)
  have q := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ h by grind)
  apply Rat.le_of_mul_le_mul_left _ (show 0 < h-A by grind)
  grind

#print axioms Lollipop.Diameter.chords
#print axioms Lollipop.Diameter.gap
#print axioms Lollipop.Diameter.main
#print axioms Lollipop.Diameter.tiny

end Lollipop.Diameter
