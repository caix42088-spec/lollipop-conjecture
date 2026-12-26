/-
  Equation (15), middle range, using only sorted voltage cuts and
  elementary edge counting. Each low-degree end of the current interval
  costs at most 1/2. Two high-degree ends cost at most 9/50 in total.
-/
import AssemblyDense
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 3000000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {φ : V → Rat}

namespace Clip

theorem half_step (s : Line b φ) {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (large : 2 ≤ s.h) {i : Nat} (hi : i < s.h) :
    2*(φ (s.pt (i+1)) - φ (s.pt i)) ≤ 1 := by
  have h := cut_budget s f bc large hi
  have l := prev_nonneg s i
  have r := gap_nonneg s (i+1)
  unfold gap level at *
  grind

theorem interval (s : Line b φ) {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (simple : Simple E) (large : 2 ≤ s.h)
    (big : 144 ≤ width b) (few : choose (width b)-rank b ≤ 6*width b)
    (k : Nat) (xs : List V) (len : xs.length = k)
    (a d : Nat) (ad : a ≤ d) (dh : d ≤ s.h)
    (cover : ∀ j, a ≤ j → j ≤ d → s.pt j ∈ light b → s.pt j ∈ xs) :
    50*(φ (s.pt d) - φ (s.pt a)) ≤ 25*(k : Rat)+9 := by
  induction k generalizing xs a d with
  | zero =>
    have empty := List.length_eq_zero_iff.mp len
    have dense : ∀ j, a ≤ j → j ≤ d → width b ≤ 6*internalDegree b (s.pt j) := by
      intro j lo hi
      by_cases h : 6*internalDegree b (s.pt j) < width b
      · have c := cover j lo hi (light_mem.mpr ⟨s.port j,h⟩)
        rw [empty] at c
        simp at c
      · grind
    have := dense_difference f simple b big few (s.port d) (s.port a)
      (dense d ad (by omega)) (dense a (by omega) ad)
    grind
  | succ k ih =>
    by_cases eq : a = d
    · subst d
      have hn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
      grind
    by_cases l : s.pt a ∈ light b
    · have mem := cover a (by omega) ad l
      have rest : (xs.erase (s.pt a)).length = k := by
        rw [List.length_erase_of_mem mem]; omega
      have h := ih _ rest (a+1) d (by omega) dh (by
        intro j lo hi low
        have ne : s.pt j ≠ s.pt a := by
          intro e
          have c := congrArg s.loc e
          rw [s.place j (by omega),s.place a (by omega)] at c
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover j (by omega) hi low))
      have cut := half_step s f bc large (show a < s.h by omega)
      grind
    by_cases r : s.pt d ∈ light b
    · have mem := cover d ad (by omega) r
      have rest : (xs.erase (s.pt d)).length = k := by
        rw [List.length_erase_of_mem mem]; omega
      have h := ih _ rest a (d-1) (by omega) (by omega) (by
        intro j lo hi low
        have ne : s.pt j ≠ s.pt d := by
          intro e
          have c := congrArg s.loc e
          rw [s.place j (by omega),s.place d dh] at c
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover j lo (by omega) low))
      have cut := half_step s f bc large (show d-1 < s.h by omega)
      rw [show d-1+1=d by omega] at cut
      grind
    have dl : width b ≤ 6*internalDegree b (s.pt a) := by
      have n : ¬6*internalDegree b (s.pt a) < width b :=
        fun h => l (light_mem.mpr ⟨s.port a,h⟩)
      grind
    have dr : width b ≤ 6*internalDegree b (s.pt d) := by
      have n : ¬6*internalDegree b (s.pt d) < width b :=
        fun h => r (light_mem.mpr ⟨s.port d,h⟩)
      grind
    have h := dense_difference f simple b big few (s.port d) (s.port a) dr dl
    have nn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
    grind

end Clip

/-- Middle regime of (15), with all hypotheses stated for the original
    graph and its irreducible projection. -/
theorem middle_diameter (con : Connected E) (simple : Simple E) (atom : Atom b)
    (big : 144 ≤ width b)
    (many : width b-3 ≤ choose (width b)-rank b)
    (few : choose (width b)-rank b ≤ 6*width b)
    {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    4 * width b * resistance con x y ≤ 3 * (choose (width b) - rank b) := by
  obtain ⟨s⟩ := line_exists b (voltage con x y) atom
  have size : width b = (s.h : Rat) := by rw [width,s.len]; grind
  have large : 2 ≤ s.h := by
    apply Rat.natCast_le_natCast.mp
    grind
  have h := Clip.interval s (voltage_current con x y) (no_cut atom) simple large big few
    (Clip.light b).length (Clip.light b) rfl 0 s.h (by omega) (by omega) (fun _ _ _ mem => mem)
  have hi := s.mono (s.loc x) s.h (s.limit x hx)
  have lo := s.mono 0 (s.loc y) (by omega)
  rw [s.recover x hx] at hi
  rw [s.recover y hy,voltage_zero] at lo
  apply Clip.final_arithmetic big many (Clip.light_count simple b big few)
    (Clip.light_deficit simple b)
  unfold resistance
  grind

#print axioms Clip.interval
#print axioms middle_diameter
end Lollipop.Assembly

