/-
  Edge-disjoint paths and the two one-sided hitting-time bounds.
  This file uses only Lean's Init. Currents and hitting times are
  specified in the weak (summed against test functions) formulation.
-/
import Init

namespace Lollipop.Network
set_option maxHeartbeats 1500000

variable {V : Type}
abbrev Edge (V : Type) := V × V

def sumE (E : List (Edge V)) (f : Edge V → Rat) : Rat :=
  (E.map f).sum

theorem sum_cons (e : Edge V) (E : List (Edge V)) (f : Edge V → Rat) :
    sumE (e::E) f = f e + sumE E f := by
  simp [sumE]

theorem sum_perm {E D : List (Edge V)} (h : E.Perm D) (f : Edge V → Rat) :
    sumE E f = sumE D f := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [sum_cons, ih]
  | swap a b E => simp only [sum_cons]; grind
  | trans h₁ h₂ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

theorem sum_append (E D : List (Edge V)) (f : Edge V → Rat) :
    sumE (E++D) f = sumE E f + sumE D f := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih => rw [List.cons_append, sum_cons, sum_cons, ih]; grind

theorem square (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- The edge list records the original orientation, whatever the walk direction. -/
inductive Walk : V → V → List (Edge V) → Prop where
  | stop (u : V) : Walk u u []
  | next {u v w : V} {E : List (Edge V)} : Walk v w E → Walk u w ((u,v)::E)
  | back {u v w : V} {E : List (Edge V)} : Walk v w E → Walk u w ((v,u)::E)

/-- The list E contains k edge-disjoint walks, with arbitrary unused edges.
    In a simple graph the graph list contains every undirected edge once. -/
inductive Routes (u v : V) : Nat → List (Edge V) → Prop where
  | unused (E : List (Edge V)) : Routes u v 0 E
  | add {k : Nat} {P D E : List (Edge V)} :
      Walk u v P → Routes u v k D → E.Perm (P++D) → Routes u v (k+1) E

def variation (φ : V → Rat) (e : Edge V) : Rat :=
  if φ e.2 ^ 2 ≤ φ e.1 ^ 2 then φ e.1 ^ 2 - φ e.2 ^ 2 else φ e.2 ^ 2 - φ e.1 ^ 2

theorem unused_nonneg (φ : V → Rat) (E : List (Edge V)) : 0 ≤ sumE E (variation φ) := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons]
    apply Rat.add_nonneg _ ih
    unfold variation
    split <;> grind

theorem walk_bound {u v : V} {E : List (Edge V)} (φ : V → Rat) (h : Walk u v E) :
    φ u ^ 2 - φ v ^ 2 ≤ sumE E (variation φ) := by
  induction h with
  | stop x => simp [sumE] <;> grind
  | next h ih =>
    rw [sum_cons]
    simp only [variation]
    split <;> grind
  | back h ih =>
    rw [sum_cons]
    simp only [variation]
    split <;> grind

theorem path_bound {u v : V} {k : Nat} {E : List (Edge V)}
    (φ : V → Rat) (h : Routes u v k E) :
    (k:Rat)*(φ u ^ 2 - φ v ^ 2) ≤ sumE E (variation φ) := by
  induction h with
  | unused E =>
    have := unused_nonneg φ E
    grind
  | add path rest perm ih =>
    rw [sum_perm perm, sum_append]
    have := walk_bound φ path
    grind

def test (φ ψ : V → Rat) (e : Edge V) : Rat :=
  (φ e.1-φ e.2)*(ψ e.1-ψ e.2)

def weight (φ : V → Rat) (e : Edge V) : Rat := φ e.1+φ e.2

def sq (φ : V → Rat) (i : V) : Rat := φ i ^ 2

/-- Unit current from u to v, in weak form. -/
def UnitCurrent (E : List (Edge V)) (u v : V) (φ : V → Rat) : Prop :=
  ∀ ψ : V → Rat, sumE E (test φ ψ) = ψ u-ψ v

/-- Weak form of the mean hitting-time equations, with target v. -/
def Hitting (E : List (Edge V)) (v : V) (H : V → Rat) : Prop :=
  H v=0 ∧ ∀ ψ : V → Rat, ψ v=0 → sumE E (test H ψ) = sumE E (weight ψ)

theorem symmetry (E : List (Edge V)) (φ ψ : V → Rat) :
    sumE E (test φ ψ)=sumE E (test ψ φ) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [sum_cons, sum_cons, ih]
    unfold test
    grind

theorem hitting_identity {u v : V} {E : List (Edge V)} {H φ : V → Rat}
    (h : Hitting E v H) (f : UnitCurrent E u v φ) (hv : φ v=0) :
    H u = sumE E (weight φ) := by
  rw [← h.2 φ hv, symmetry, f H, h.1]
  grind

theorem edge_square (φ : V → Rat) (h : ∀ i, 0 ≤ φ i) (e : Edge V) (b : Rat) :
    2*b*variation φ e ≤ weight φ e + b^2 * test φ (sq φ) e := by
  have w := Rat.add_nonneg (h e.1) (h e.2)
  unfold variation weight test sq
  split
  · have := Rat.mul_nonneg w (square (1-b*(φ e.1-φ e.2)))
    grind
  · have := Rat.mul_nonneg w (square (1-b*(φ e.2-φ e.1)))
    grind

theorem sum_squares (E : List (Edge V)) (φ : V → Rat) (h : ∀ i, 0 ≤ φ i) (b : Rat) :
    2*b*sumE E (variation φ) ≤ sumE E (weight φ) + b^2 * sumE E (test φ (sq φ)) := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons, sum_cons, sum_cons]
    have := edge_square φ h e b
    grind

/-- The one-sided inequality H(u,v) ≥ k² R² of equation (2). -/
theorem one_side {u v : V} {k : Nat} {E : List (Edge V)} {H φ : V → Rat}
    (routes : Routes u v k E) (hit : Hitting E v H) (flow : UnitCurrent E u v φ)
    (hv : φ v=0) (nonnegative : ∀ i, 0 ≤ φ i) :
    (k:Rat)^2 * (φ u)^2 ≤ H u := by
  have y := sum_squares E φ nonnegative k
  rw [flow (sq φ), ← hitting_identity hit flow hv] at y
  unfold sq at y
  have t : 0 ≤ 2*(k:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left (path_bound φ routes) t
  rw [hv] at y this
  have bound := Rat.le_trans this y
  clear this y
  have id (x z : Rat) : 2*x*(x*(z^2-(0:Rat)^2))=2*(x^2*z^2) := by grind
  rw [id, show (φ u)^2-(0:Rat)^2=(φ u)^2 by grind] at bound
  grind

theorem concat_walk {u v w : V} {E D : List (Edge V)}
    (a : Walk u v E) (b : Walk v w D) : Walk u w (E++D) := by
  induction a with
  | stop => exact b
  | next _ ih => exact .next (ih b)
  | back _ ih => exact .back (ih b)

theorem reverse_walk {u v : V} {E : List (Edge V)} (a : Walk u v E) :
    Walk v u E.reverse := by
  induction a with
  | stop => exact .stop _
  | next _ ih =>
    rw [List.reverse_cons]
    exact concat_walk ih (.back (.stop _))
  | back _ ih =>
    rw [List.reverse_cons]
    exact concat_walk ih (.next (.stop _))

theorem reverse_paths {u v : V} {k : Nat} {E : List (Edge V)} (h : Routes u v k E) :
    Routes v u k E := by
  induction h with
  | unused E => exact .unused E
  | @add k P D E path rest perm ih =>
    exact .add (reverse_walk path) ih (perm.trans ((List.reverse_perm P).symm.append_right D))

def reversed (φ : V → Rat) (u : V) (x : V) := φ u-φ x

theorem reverse_test (E : List (Edge V)) (φ ψ : V → Rat) (u : V) :
    sumE E (test (reversed φ u) ψ) = -sumE E (test φ ψ) := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons, sum_cons, ih]
    unfold test reversed
    grind

theorem opposite {u v : V} {E : List (Edge V)} {φ : V → Rat} (f : UnitCurrent E u v φ) :
    UnitCurrent E v u (reversed φ u) := by
  intro ψ
  rw [reverse_test, f ψ]
  grind

theorem commute_sum (E : List (Edge V)) (φ : V → Rat) (u : V) :
    sumE E (weight φ)+sumE E (weight (reversed φ u)) = 2*(E.length:Rat)*φ u := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons, sum_cons, List.length_cons]
    unfold weight reversed at *
    grind

theorem commute {u v : V} {E : List (Edge V)} {H J φ : V → Rat}
    (hit : Hitting E v H) (back : Hitting E u J) (flow : UnitCurrent E u v φ)
    (hv : φ v=0) : H u+J v = 2*(E.length:Rat)*φ u := by
  have hu : reversed φ u u=0 := by unfold reversed; grind
  rw [hitting_identity hit flow hv, hitting_identity back (opposite flow) hu]
  exact commute_sum E φ u

/-- Connectivity specified as a sublist walk for each ordered pair. -/
def Connected (E : List (Edge V)) : Prop :=
  ∀ u v : V, ∃ P : List (Edge V), Walk u v P ∧ ∀ e ∈ P, e ∈ E

def cut (φ : V → Rat) (x : V) : Rat := if φ x < 0 then 1 else 0

theorem cut_edge (φ : V → Rat) (e : Edge V) :
    test φ (cut φ) e ≤ 0 ∧ (test φ (cut φ) e = 0 → cut φ e.1=cut φ e.2) := by
  unfold test cut
  split <;> split <;> grind

theorem cut_sum (φ : V → Rat) (E : List (Edge V)) :
    sumE E (test φ (cut φ)) ≤ 0 ∧
    (0 ≤ sumE E (test φ (cut φ)) → ∀ e ∈ E, cut φ e.1=cut φ e.2) := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons]
    obtain ⟨a,b⟩ := cut_edge φ e
    obtain ⟨c,d⟩ := ih
    constructor
    · grind
    · intro h j hj
      rcases List.mem_cons.mp hj with he|hm
      · exact he.symm ▸ b (by grind)
      · exact d (by grind) j hm

theorem walk_equal {u v : V} {E : List (Edge V)} (path : Walk u v E) (f : V → Rat)
    (h : ∀ e ∈ E, f e.1=f e.2) : f u=f v := by
  induction path with
  | stop => rfl
  | next _ ih =>
    exact Eq.trans (h _ List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
  | back _ ih =>
    exact Eq.trans (h _ List.mem_cons_self).symm (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- Weak maximum principle, derived directly from the unit-current equations. -/
theorem nonnegative {u v : V} {E : List (Edge V)} {φ : V → Rat}
    (con : Connected E) (f : UnitCurrent E u v φ) (hv : φ v = 0) : ∀ i, 0 ≤ φ i := by
  have h : cut φ v=0 := by unfold cut; split <;> grind
  have hh : 0 ≤ sumE E (test φ (cut φ)) := by
    rw [f (cut φ),h]
    unfold cut
    split <;> grind
  have equal := (cut_sum φ E).2 hh
  intro i
  obtain ⟨P,walk,sub⟩ := con i v
  have he := walk_equal walk (cut φ) (fun j hj => equal j (sub j hj))
  rw [h] at he
  unfold cut at he
  split at he <;> grind

/-- The bound used in (2) and (5): the maximum of the directed costs
    is at most commute time minus k² times the resistance squared. -/
theorem max_bound {u v : V} {k : Nat} {E : List (Edge V)} {H J φ : V → Rat}
    (con : Connected E) (routes : Routes u v k E)
    (hit : Hitting E v H) (back : Hitting E u J)
    (flow : UnitCurrent E u v φ) (hv : φ v=0) :
    max (H u) (J v) ≤ 2*(E.length:Rat)*φ u - (k:Rat)^2 * (φ u)^2 := by
  have a := one_side routes hit flow hv (nonnegative con flow hv)
  have hu : reversed φ u u=0 := by unfold reversed; grind
  have b := one_side (reverse_paths routes) back (opposite flow) hu
    (nonnegative con (opposite flow) hu)
  have hr : reversed φ u v=φ u := by unfold reversed; grind
  rw [hr] at b
  have c := commute hit back flow hv
  rw [Rat.max_def]
  split <;> grind

#print axioms Lollipop.Network.max_bound

end Lollipop.Network
