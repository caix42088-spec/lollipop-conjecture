/-
  The unit-current lower bound with two disjoint routes. Sorting the
  squared voltages turns total variation into a sum of cut weights.
  Every nontrivial cut in a nonbridge block is crossed at least twice.
-/
import AssemblyRefined
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 2200000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {φ : V → Rat}

namespace Coarea
variable (s : Line b φ)

def clipped (k : Nat) (x : V) := min (level s k) (φ (b.proj x))

def spread (k : Nat) (e : Edge V) :=
  if s.loc (b.proj e.1) ≤ s.loc (b.proj e.2)
  then clipped s k e.2 - clipped s k e.1
  else clipped s k e.1 - clipped s k e.2

theorem step (k : Nat) (x : V) :
    clipped s (k+1) x - clipped s k x =
    if low s k (b.proj x) then 0 else gap s k := by
  have eq := s.recover _ (b.port x)
  unfold clipped gap level low
  by_cases h : s.loc (b.proj x) ≤ k
  · have a := s.mono _ _ h
    have c := s.mono (s.loc (b.proj x)) (k+1) (by omega)
    rw [Rat.min_def,Rat.min_def]
    simp only [decide_eq_true_eq]
    split <;> split <;> grind
  · have a := s.mono k (s.loc (b.proj x)) (by omega)
    have c := s.mono (k+1) (s.loc (b.proj x)) (by omega)
    rw [Rat.min_def,Rat.min_def]
    simp only [decide_eq_true_eq]
    split <;> split <;> grind

theorem advance (k : Nat) (e : Edge V) :
    spread s (k+1) e = spread s k e + gap s k*crosses s k e := by
  have a := step s k e.1
  have c := step s k e.2
  unfold spread crosses
  unfold low at *
  simp only [decide_eq_true_eq] at *
  split <;> split at a <;> split at c <;> grind

theorem sweep (bc : Biconnected b) (large : 2 ≤ s.h) (k : Nat) (fit : k ≤ s.h) :
    2*(level s k-level s 0) ≤ total E (spread s k) := by
  induction k with
  | zero =>
    have z (x : V) : clipped s 0 x = level s 0 := by
      have := s.mono 0 (s.loc (b.proj x)) (by omega)
      rw [s.recover _ (b.port x)] at this
      unfold clipped level
      rw [Rat.min_def]; split <;> grind
    have eq : spread s 0 = fun _ => 0 := by
      funext e; unfold spread; rw [z,z]; grind
    rw [eq,sum_zero]
    grind
  | succ k ih =>
    have t := ih (by omega)
    have cost := Rat.mul_le_mul_of_nonneg_left (two_cross s (k:=k) fit large bc) (gap_nonneg s k)
    rw [sum_congr E (fun e _ => advance s k e),total_add E (spread s k)
        (fun e => gap s k*crosses s k e),total_scalar E _ (crosses s k)]
    unfold gap at cost ⊢
    grind

theorem twice_variation (con : Connected E) (atom : Atom b) (large : 2 ≤ width b)
    {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    2*(resistance con x y)^2 ≤ sumE E (variation (voltage con x y)) := by
  classical
  let u := voltage con x y
  obtain ⟨l⟩ := line_exists b (sq u) atom
  have n : 2 ≤ l.h := by
    unfold width at large
    rw [l.len] at large
    apply Rat.natCast_le_natCast.mp
    grind
  have low := l.mono 0 (l.loc y) (by omega)
  have high := l.mono (l.loc x) l.h (l.limit _ hx)
  rw [l.recover y hy] at low
  rw [l.recover x hx] at high
  have cost := sweep l (no_cut atom) n _ (Nat.le_refl _)
  have eq (i : V) : clipped l l.h i = sq u i := by
    have h := l.mono _ _ (l.limit _ (b.port i))
    rw [l.recover _ (b.port i)] at h
    unfold clipped level
    have q : sq u (b.proj i) = sq u i := by
      unfold sq u
      rw [voltage_fixed con hx hy]
    rw [Rat.min_def]
    split <;> grind
  have le : total E (spread l l.h) ≤ sumE E (variation u) := by
    apply sum_le_on
    intro e _
    unfold spread variation
    rw [eq,eq]
    unfold sq
    split <;> split <;> grind
  have zero : u y = 0 := voltage_zero con _ _
  unfold level at cost
  unfold sq at cost low high
  change 2*(u x)^2 ≤ sumE E (variation u)
  rw [zero] at low
  have bound := Rat.le_trans cost le
  grind

theorem hitting (con : Connected E) (atom : Atom b) (large : 2 ≤ width b)
    {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    4*(resistance con x y)^2 ≤ hittingTime con x y := by
  let u := voltage con x y
  have f := voltage_current con x y
  have z := voltage_zero con x y
  have nn := nonnegative con f z
  have h := sum_squares E _ nn 2
  rw [f (sq (voltage con x y)),← hitting_identity (H := fun i => hittingTime con i y)
    (hittingTime_equation con y) f z] at h
  have mul := Rat.mul_le_mul_of_nonneg_left (twice_variation con atom large hx hy)
    (show 0 ≤ (2:Rat)*2 by grind)
  unfold sq resistance at *
  rw [z] at h
  grind

end Coarea
#print axioms Lollipop.Assembly.Coarea.hitting
end Lollipop.Assembly
