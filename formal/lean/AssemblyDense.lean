/-
  Low-degree counting without iterative deletion. The induced graph
  on the complementary set of ports has at most choose(q) edges.
-/
import AssemblyClip
namespace Lollipop.Assembly.Clip
open Network Local
set_option maxHeartbeats 3000000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}

def sparse (b : Piece E) (i : V) := decide (6*internalDegree b i < width b)
def light (b : Piece E) := b.ports.filter (sparse b)
def heavy (b : Piece E) := b.ports.filter (fun i => !sparse b i)

theorem light_mem {i : V} :
    i ∈ light b ↔ i ∈ b.ports ∧ 6*internalDegree b i < width b := by
  simp [light,sparse]

theorem either_shore (b : Piece E) {i : V} (h : i ∈ b.ports) :
    i ∈ light b ∨ i ∈ heavy b := by
  cases e : sparse b i <;> simp [light,heavy,e,h]

theorem cost_light (b : Piece E) (e : Edge V) :
    keeps b e ≤ pairs (fun i j => link b i j e) (heavy b) +
      total (light b) (fun i => incidentAt b i e) := by
  have nd : (heavy b).Nodup := b.distinct.sublist List.filter_sublist
  have nn (i : V) : 0 ≤ incidentAt b i e := square _
  have nonneg := (sum_ge (light b) (fun i => incidentAt b i e) (fun i _ => nn i)).1
  unfold keeps
  split
  next eq =>
    have := zero_link _ nd b e eq
    grind
  next ne =>
    rw [pair_link _ nd b e ne]
    have a := either_shore b (b.port e.1)
    have c := either_shore b (b.port e.2)
    have bound : ∀ i ∈ light b, (b.proj e.1 = i ∨ b.proj e.2 = i) →
        1 ≤ total (light b) (fun j => incidentAt b j e) := by
      intro i hi eq
      have h := one_member (light b) nn hi
      have val : incidentAt b i e = 1 := by
        unfold incidentAt pin mark
        split <;> split <;> grind
      rwa [val] at h
    split <;> split <;> grind

theorem light_cap (simple : Simple E) (b : Piece E) :
    edgeCount b ≤ choose (heavy b).length + total (light b) (internalDegree b) := by
  have le := sum_le_on E (fun e _ => cost_light b e)
  rw [total_add E (fun e => pairs (fun i j => link b i j e) (heavy b))
      (fun e => total (light b) (fun i => incidentAt b i e)),
    sum_swap E (light b) (fun e i => incidentAt b i e)] at le
  have cap := internal_cap simple b (heavy b) (b.distinct.sublist List.filter_sublist)
  change total E (keeps b) ≤ choose (heavy b).length +
    total (light b) (fun i => total E (incidentAt b i))
  grind

omit [DecidableEq V] in
theorem count_split (xs : List V) (f : V → Bool) :
    (xs.filter f).length + (xs.filter (fun i => !f i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

theorem light_deficit (simple : Simple E) (b : Piece E) :
    let s : Rat := (light b).length
    5 * width b * s - 3 * s * (s-1) ≤ 6 * (choose (width b) - rank b) := by
  have len : (light b).length + (heavy b).length = b.ports.length :=
    count_split b.ports (sparse b)
  have c := congrArg (fun k : Nat => (k : Rat)) len
  have deg : total (light b) (fun i => 6*internalDegree b i) ≤
      total (light b) (fun _ => width b) := by
    apply sum_le_on
    intro i hi
    exact Rat.le_of_lt (light_mem.mp hi).2
  rw [total_scalar (light b) 6 (internalDegree b),sum_constant] at deg
  have cap := light_cap simple b
  have d : ((heavy b).length : Rat) = (b.ports.length : Rat) - (light b).length := by grind
  rw [d] at cap
  dsimp only
  unfold choose rank width at *
  grind

omit [DecidableEq V] in
theorem count_bound {h A s : Rat} (big : 144 ≤ h) (few : A ≤ 6*h)
    (nn : 0 ≤ s) (size : s ≤ h+1)
    (bound : 5*h*s - 3*s*(s-1) ≤ 6*A) : s ≤ 8 := by
  have a := Rat.mul_le_mul_of_nonneg_left (show s-1 ≤ h by grind) nn
  have coarse : 2*h*s ≤ 36*h := by grind
  have le : s ≤ 18 := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < h by grind)
    grind
  have c := Rat.mul_le_mul_of_nonneg_left (show s-1 ≤ 17 by grind) nn
  have e := Rat.mul_le_mul_of_nonneg_right big nn
  apply Rat.le_of_mul_le_mul_left _ (show 0 < h by grind)
  grind

theorem light_count (simple : Simple E) (b : Piece E)
    (big : 144 ≤ width b) (few : choose (width b)-rank b ≤ 6*width b) :
    ((light b).length : Rat) ≤ 8 := by
  have len : (light b).length ≤ b.ports.length := List.length_filter_le _ _
  have h := Rat.natCast_le_natCast.mpr len
  apply count_bound big few Rat.natCast_nonneg _ (light_deficit simple b)
  unfold width
  grind

omit [DecidableEq V] in
theorem final_arithmetic {h A R : Rat} {s : Nat} (big : 144 ≤ h)
    (many : h-3 ≤ A) (small : (s : Rat) ≤ 8)
    (bound : 5*h*s - 3*(s : Rat)*((s : Rat)-1) ≤ 6*A)
    (range : 50*R ≤ 25*(s : Rat) + 9) : 4*h*R ≤ 3*A := by
  have pos : 0 ≤ h := by grind
  have a := Rat.mul_le_mul_of_nonneg_left range pos
  by_cases tiny : s ≤ 1
  · have h₁ := Rat.natCast_le_natCast.mpr tiny
    have c := Rat.mul_le_mul_of_nonneg_left h₁ pos
    grind
  · have nn : 0 ≤ (s : Rat) := Rat.natCast_nonneg
    have h₂ := Rat.natCast_le_natCast.mpr (show 2 ≤ s by omega)
    have c := Rat.mul_le_mul_of_nonneg_left h₂ pos
    have d := Rat.mul_le_mul_of_nonneg_right big nn
    have e := Rat.mul_le_mul_of_nonneg_left small nn
    grind

#print axioms light_deficit
#print axioms light_count
#print axioms final_arithmetic
end Lollipop.Assembly.Clip

