/-
  A voltage-order proof of the diameter bound. Every cut between two
  consecutive ports carries at most a unit of current. At least two
  edges cross it. An edge avoiding a boundary port also pays for the
  gap on its other side. These two bonuses can be on the same edge.
-/
import AssemblyOrder
import Existence
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 2000000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {φ : V → Rat}
variable (s : Line b φ)

def level (k : Nat) := φ (s.pt k)
def gap (k : Nat) := level s (k+1) - level s k
def before (k : Nat) := level s k - level s (k-1)
def high (k : Nat) (x : V) : Rat := if low s k (b.proj x) then 0 else 1

theorem gap_nonneg (k : Nat) : 0 ≤ gap s k := by
  have := s.mono k (k+1) (by omega)
  unfold gap level
  grind

theorem prev_nonneg (k : Nat) : 0 ≤ before s k := by
  have := s.mono (k-1) k (by omega)
  unfold before level
  grind

variable [DecidableEq V]

theorem oriented {k : Nat} (_hk : k < s.h) {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports)
    (l : low s k x = true) (r : low s k y = false) :
    gap s k + before s k * (if x = s.pt k ∨ y = s.pt k then 0 else 1) +
      gap s (k+1) * (if x = s.pt (k+1) ∨ y = s.pt (k+1) then 0 else 1) ≤ φ y - φ x := by
  have a := s.recover _ hx
  have c := s.recover _ hy
  have m : s.loc x ≤ k := by simpa [low] using l
  have n : k < s.loc y := by simpa [low] using r
  have l₁ := s.mono _ _ m
  have r₁ := s.mono (k+1) (s.loc y) (by omega)
  have l₂ : x ≠ s.pt k → φ x ≤ φ (s.pt (k-1)) := by
    intro ne
    have lt : s.loc x ≠ k := by grind
    have := s.mono (s.loc x) (k-1) (by omega)
    grind
  have r₂ : y ≠ s.pt (k+1) → φ (s.pt (k+1+1)) ≤ φ y := by
    intro ne
    have lt : s.loc y ≠ k+1 := by grind
    have := s.mono (k+1+1) (s.loc y) (by omega)
    grind
  unfold gap before level
  split <;> split <;> grind

def price (k : Nat) (e : Edge V) :=
  gap s k * crosses s k e +
    before s k * avoid s k (s.pt k) e +
    gap s (k+1) * avoid s k (s.pt (k+1)) e

theorem price_le {k : Nat} (hk : k < s.h) (e : Edge V) (he : e ∈ E) :
    price s k e ≤ test φ (high s k) e := by
  by_cases eq : low s k (b.proj e.1) = low s k (b.proj e.2)
  · unfold price avoid crosses test high
    rw [eq]
    simp <;> grind
  · have p := b.port e.1
    have q := b.port e.2
    obtain ⟨a,c⟩ := (b.retract e he).resolve_left (by grind)
    cases l : low s k (b.proj e.1)
    · have r : low s k (b.proj e.2) = true := by grind
      have h := oriented s hk q p r l
      unfold price avoid crosses test high
      rw [l,r]
      simp
      grind
    · have r : low s k (b.proj e.2) = false := by grind
      have h := oriented s hk p q l r
      unfold price avoid crosses test high
      rw [l,r]
      simp
      grind

theorem cut_budget {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (large : 2 ≤ s.h) {k : Nat} (hk : k < s.h) :
    2*gap s k + before s k + gap s (k+1) ≤ 1 := by
  have h := sum_le_on E (price_le s hk)
  have eq : total E (test φ (high s k)) = high s k x - high s k y := f _
  have cap : high s k x - high s k y ≤ 1 := by unfold high; split <;> split <;> grind
  rw [eq] at h
  unfold price at h
  rw [total_add E (fun e => gap s k * crosses s k e + before s k * avoid s k (s.pt k) e)
      (fun e => gap s (k+1) * avoid s k (s.pt (k+1)) e),
      total_add E (fun e => gap s k * crosses s k e) (fun e => before s k * avoid s k (s.pt k) e),
      total_scalar E (gap s k) (crosses s k),total_scalar E (before s k) (avoid s k (s.pt k)),
      total_scalar E (gap s (k+1)) (avoid s k (s.pt (k+1)))] at h
  have g := Rat.mul_le_mul_of_nonneg_left (two_cross s hk large bc) (gap_nonneg s k)
  have l : before s k ≤ before s k * total E (avoid s k (s.pt k)) := by
    by_cases pos : 0 < k
    · have := Rat.mul_le_mul_of_nonneg_left (left_count s hk pos bc) (prev_nonneg s k)
      grind
    · have t : k = 0 := by omega
      rw [t]
      unfold before
      simp <;> grind
  have r : gap s (k+1) ≤ gap s (k+1) * total E (avoid s k (s.pt (k+1))) := by
    by_cases endp : k+1 < s.h
    · have := Rat.mul_le_mul_of_nonneg_left (right_count s endp bc) (gap_nonneg s (k+1))
      grind
    · have t : k+1 = s.h := by omega
      rw [t]
      unfold gap level
      rw [s.last]
      grind
  grind

theorem accumulated {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (large : 2 ≤ s.h) (n : Nat) (hn : n ≤ s.h) :
    2*(level s n - level s 0) + (level s (n-1) - level s 0) +
      (level s (n+1)-level s 1) ≤ (n:Rat) := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    have h := cut_budget s f bc large (show n < s.h by omega)
    have old := ih (by omega)
    unfold gap before at h
    rw [Nat.succ_sub_one]
    grind

theorem voltage_range {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (large : 2 ≤ s.h) (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    3*(φ x-φ y) ≤ (s.h:Rat) := by
  have h := accumulated s f bc large s.h (Nat.le_refl _)
  have l := s.mono 0 (s.loc y) (by omega)
  have r := s.mono (s.loc x) s.h (s.limit x hx)
  have m := s.mono 1 (s.h-1) (by omega)
  unfold level at h
  rw [s.last] at h
  rw [s.recover _ hx] at r
  rw [s.recover _ hy] at l
  grind

theorem diameter (con : Connected E) (atom : Atom b) (large : 2 ≤ width b)
    {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    3*resistance con x y ≤ width b := by
  obtain ⟨line⟩ := line_exists b (voltage con x y) atom
  have h : width b = (line.h:Rat) := by rw [width,line.len]; grind
  have big : 2 ≤ line.h := by
    apply Rat.natCast_le_natCast.mp
    grind
  have := voltage_range line (voltage_current con x y) (no_cut atom) big hx hy
  rw [voltage_zero] at this
  unfold resistance
  grind

#print axioms Lollipop.Assembly.diameter
end Lollipop.Assembly
