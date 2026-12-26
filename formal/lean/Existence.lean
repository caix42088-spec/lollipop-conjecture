/-
  Grounded Poisson equations on a finite list of edges, over Rat.
  No list of vertices, rank oracle or invertibility axiom is needed.
  The connectivity hypothesis from Network implies that a fixed vertex
  and the endpoints of the listed edges enumerate the whole type.

  We enlarge the space of admissible functions one vertex at a time.
  Orthogonalising a newly added coordinate against the old space gives
  a direction of nonzero energy. One rational division then enforces the
  new equation without changing any old one.
-/
import Network

namespace Lollipop.Network
set_option maxHeartbeats 1500000
variable {V : Type}

def plusScaled (f : V → Rat) (a : Rat) (g : V → Rat) : V → Rat :=
  fun i => f i + a * g i

def IsLinearForm (F : (V → Rat) → Rat) : Prop :=
  ∀ (f : V → Rat) (a : Rat) (g : V → Rat),
    F (plusScaled f a g) = F f + a * F g

theorem form_zero {F : (V → Rat) → Rat} (lin : IsLinearForm F) :
    F (fun _ => 0) = 0 := by
  have t := lin (fun _ => 0) 1 (fun _ => 0)
  have key : plusScaled (fun _ : V => 0) 1 (fun _ => 0) = (fun _ => 0) := by
    funext i
    unfold plusScaled
    grind
  rw [key] at t
  grind

theorem energy_right (E : List (Edge V)) (f : V → Rat) :
    IsLinearForm (fun g => sumE E (test f g)) := by
  intro g a k
  dsimp only
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    unfold test plusScaled
    grind

theorem energy_left (E : List (Edge V)) (g : V → Rat) :
    IsLinearForm (fun f => sumE E (test f g)) := by
  intro f a k
  dsimp only
  rw [symmetry E _ g, symmetry E f g, symmetry E k g]
  exact energy_right E g f a k

theorem weight_linear (E : List (Edge V)) :
    IsLinearForm (fun g => sumE E (weight g)) := by
  intro g a k
  dsimp only
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    unfold weight plusScaled
    grind

theorem energy_zero_edges (E : List (Edge V)) (f : V → Rat) :
    0 ≤ sumE E (test f f) ∧
    (sumE E (test f f) = 0 → ∀ e ∈ E, f e.1 = f e.2) := by
  induction E with
  | nil => simp [sumE] <;> grind
  | cons e E ih =>
    rw [sum_cons]
    have he : 0 ≤ test f f e := by
      have := square (f e.1 - f e.2)
      unfold test
      grind
    obtain ⟨hn,hz⟩ := ih
    refine ⟨Rat.add_nonneg he hn, ?_⟩
    intro h j hj
    rcases List.mem_cons.mp hj with hje|hm
    · subst j
      have hx : test f f e = 0 := by grind
      unfold test at hx
      have := Rat.mul_eq_zero.mp hx
      grind
    · exact hz (by grind) j hm

theorem grounded_zero {E : List (Edge V)} (con : Connected E)
    {v : V} {f : V → Rat} (hv : f v = 0)
    (h : sumE E (test f f) = 0) : f = (fun _ => 0) := by
  have edge := (energy_zero_edges E f).2 h
  funext x
  obtain ⟨P,walk,sub⟩ := con x v
  exact (walk_equal walk f (fun e he => edge e (sub e he))).trans hv

/-- A list may contain repeated coordinates. The grounded coordinate is
    never free, even when it appears in the list. -/
def FreeOn (v : V) (S : List V) (f : V → Rat) : Prop :=
  f v = 0 ∧ ∀ x, x ∉ S → f x = 0

theorem FreeOn.extend {v x : V} {S : List V} {f : V → Rat}
    (h : FreeOn v S f) : FreeOn v (x :: S) f := by
  exact ⟨h.1, fun i hi => h.2 i (fun m => hi (List.mem_cons_of_mem x m))⟩

theorem FreeOn.combine {v : V} {S : List V} {f g : V → Rat}
    (hf : FreeOn v S f) (hg : FreeOn v S g) (a : Rat) :
    FreeOn v S (plusScaled f a g) := by
  refine ⟨?_, ?_⟩
  · unfold plusScaled
    rw [hf.1, hg.1]
    grind
  · intro i hi
    unfold plusScaled
    rw [hf.2 i hi, hg.2 i hi]
    grind

theorem FreeOn.restrict {v x : V} {S : List V} {f : V → Rat}
    (h : FreeOn v (x :: S) f) (hx : f x = 0) : FreeOn v S f := by
  refine ⟨h.1, ?_⟩
  intro i hi
  by_cases e : i = x
  · exact e.symm ▸ hx
  · exact h.2 i (fun m => (List.mem_cons.mp m).elim e hi)

theorem FreeOn.redundant {v x : V} {S : List V} {f : V → Rat}
    (h : FreeOn v (x :: S) f) (hx : x = v ∨ x ∈ S) : FreeOn v S f := by
  rcases hx with eq|mem
  · exact h.restrict (eq.symm ▸ h.1)
  · refine ⟨h.1, ?_⟩
    intro i hi
    exact h.2 i (fun m => (List.mem_cons.mp m).elim (fun e => hi (e.symm ▸ mem)) hi)

theorem energy_step (E : List (Edge V)) (f : V → Rat) (a : Rat) (g k : V → Rat) :
    sumE E (test (plusScaled f a g) k) =
    sumE E (test f k) + a * sumE E (test g k) :=
  energy_left E k f a g

theorem energy_step_right (E : List (Edge V)) (k f : V → Rat) (a : Rat) (g : V → Rat) :
    sumE E (test k (plusScaled f a g)) =
    sumE E (test k f) + a * sumE E (test k g) :=
  energy_right E k f a g

def atVertex [DecidableEq V] (x i : V) : Rat := if i = x then 1 else 0

theorem atVertex_free [DecidableEq V] {x v : V} (S : List V) (h : x ≠ v) :
    FreeOn v (x :: S) (atVertex x) := by
  refine ⟨by simp [atVertex, Ne.symm h], ?_⟩
  intro i hi
  exact ite_eq_right (fun e => hi (List.mem_cons.mpr (Or.inl e)))

/-- The grounded Riesz problem for a prescribed list of free vertices. -/
theorem solve_on_list {E : List (Edge V)} (con : Connected E)
    (v : V) (S : List V) :
    ∀ F : (V → Rat) → Rat, IsLinearForm F →
    ∃ H : V → Rat, FreeOn v S H ∧
      ∀ ψ, FreeOn v S ψ → sumE E (test H ψ) = F ψ := by
  classical
  induction S with
  | nil =>
    intro F lin
    refine ⟨fun _ => 0, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
    intro ψ free
    have eq : ψ = fun _ => 0 := funext (fun i => free.2 i (by simp))
    rw [eq, form_zero lin]
    exact form_zero (energy_right E (fun _ => 0))
  | cons x S ih =>
    intro F lin
    obtain ⟨H, hf, hsol⟩ := ih F lin
    by_cases old : x = v ∨ x ∈ S
    · exact ⟨H,hf.extend, fun ψ hψ => hsol ψ (hψ.redundant old)⟩
    have hx : x ≠ v := fun e => old (Or.inl e)
    have hn : x ∉ S := fun m => old (Or.inr m)
    obtain ⟨Y,yf,ysol⟩ := ih _ (energy_right E (atVertex x))
    let w := plusScaled (atVertex x) (-1) Y
    have wf : FreeOn v (x :: S) w := (atVertex_free S hx).combine yf.extend _
    have wx : w x = 1 := by
      simp [w,plusScaled,atVertex,yf.2 x hn] <;> grind
    have orth : ∀ ψ, FreeOn v S ψ → sumE E (test w ψ) = 0 := by
      intro ψ free
      have sy := ysol ψ free
      unfold w
      rw [energy_step, sy]
      grind
    have pos : sumE E (test w w) ≠ 0 := by
      intro hz
      have eq := grounded_zero con wf.1 hz
      rw [eq] at wx
      exact absurd wx (show (0 : Rat) ≠ 1 by decide)
    let c := (F w - sumE E (test H w)) / sumE E (test w w)
    let K := plusScaled H c w
    have kw : sumE E (test K w) = F w := by
      unfold K c
      rw [energy_step, Rat.div_mul_cancel pos]
      grind
    have kold : ∀ ψ, FreeOn v S ψ → sumE E (test K ψ) = F ψ := by
      intro ψ free
      unfold K
      rw [energy_step, orth ψ free, hsol ψ free]
      grind
    refine ⟨K,hf.extend.combine wf c,?_⟩
    intro ψ free
    have frest : FreeOn v S (plusScaled ψ (-(ψ x)) w) := by
      apply (free.combine wf _).restrict
      unfold plusScaled
      rw [wx]
      grind
    have id := kold _ frest
    rw [energy_step_right, kw, lin ψ _ w] at id
    grind

/-- The graph can have one vertex and no edges. In that case the target
    itself is the only enumerated vertex. -/
def verticesFrom (v : V) (E : List (Edge V)) :=
  v :: E.flatMap (fun e => [e.1, e.2])

theorem verticesFrom_complete {E : List (Edge V)} (con : Connected E)
    (v x : V) : x ∈ verticesFrom v E := by
  obtain ⟨P,walk,sub⟩ := con x v
  unfold verticesFrom
  cases walk with
  | stop => exact List.mem_cons_self
  | next =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,sub _ List.mem_cons_self,List.mem_cons_self⟩)
  | back =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,sub _ List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩)

def GroundedEquation (E : List (Edge V)) (v : V)
    (F : (V → Rat) → Rat) (H : V → Rat) : Prop :=
  H v = 0 ∧ ∀ ψ : V → Rat, ψ v = 0 → sumE E (test H ψ) = F ψ

theorem grounded_exists {E : List (Edge V)} (con : Connected E)
    (v : V) {F : (V → Rat) → Rat} (lin : IsLinearForm F) :
    ∃ H : V → Rat, GroundedEquation E v F H := by
  obtain ⟨H,free,sol⟩ := solve_on_list con v (verticesFrom v E) F lin
  exact ⟨H,free.1,fun ψ hv =>
    sol ψ ⟨hv,fun x hn => absurd (verticesFrom_complete con v x) hn⟩⟩

theorem grounded_unique {E : List (Edge V)} (con : Connected E)
    {v : V} {F : (V → Rat) → Rat} {H K : V → Rat}
    (h : GroundedEquation E v F H) (k : GroundedEquation E v F K) : H = K := by
  let w := plusScaled H (-1) K
  have wv : w v = 0 := by
    unfold w plusScaled
    rw [h.1, k.1]
    grind
  have hz : sumE E (test w w) = 0 := by
    rw [show w = plusScaled H (-1) K from rfl, energy_step,
      h.2 _ wv, k.2 _ wv]
    grind
  have eq := grounded_zero con wv hz
  funext x
  have e := congrFun eq x
  change H x + (-1) * K x = 0 at e
  grind

theorem hitting_exists {E : List (Edge V)} (con : Connected E) (v : V) :
    ∃ H : V → Rat, Hitting E v H :=
  grounded_exists con v (weight_linear E)

theorem hitting_unique {E : List (Edge V)} (con : Connected E)
    {v : V} {H K : V → Rat} (h : Hitting E v H) (k : Hitting E v K) : H = K :=
  grounded_unique (F := fun ψ => sumE E (weight ψ)) con h k

theorem hitting_exists_unique {E : List (Edge V)} (con : Connected E) (v : V) :
    ∃ H : V → Rat, Hitting E v H ∧ ∀ K, Hitting E v K → K = H := by
  obtain ⟨H,h⟩ := hitting_exists con v
  exact ⟨H,h,fun _ k => hitting_unique con k h⟩

/-- Testing against the grounded subspace already suffices for unit current.
    Reverse the sign of the test and add its value at the target. -/
theorem current_grounded_iff {E : List (Edge V)} {u v : V} {φ : V → Rat} :
    GroundedEquation E v (fun ψ => ψ u - ψ v) φ ↔
      φ v = 0 ∧ UnitCurrent E u v φ := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro ψ
    have hv : reversed ψ v v = 0 := by unfold reversed; grind
    have he := h.2 (reversed ψ v) hv
    rw [symmetry, reverse_test, symmetry] at he
    unfold reversed at he
    grind
  · exact fun h => ⟨h.1, fun ψ _ => h.2 ψ⟩

theorem unitCurrent_exists {E : List (Edge V)} (con : Connected E) (u v : V) :
    ∃ φ : V → Rat, φ v = 0 ∧ UnitCurrent E u v φ := by
  have lin : IsLinearForm (fun ψ : V → Rat => ψ u - ψ v) := by
    intro f a g
    unfold plusScaled
    grind
  obtain ⟨φ,h⟩ := grounded_exists con v lin
  exact ⟨φ,current_grounded_iff.mp h⟩

theorem unitCurrent_unique {E : List (Edge V)} (con : Connected E)
    {u v : V} {φ ψ : V → Rat} (h : UnitCurrent E u v φ) (k : UnitCurrent E u v ψ)
    (hv : φ v = 0) (kv : ψ v = 0) : φ = ψ :=
  grounded_unique con (current_grounded_iff.mpr ⟨hv,h⟩)
    (current_grounded_iff.mpr ⟨kv,k⟩)

theorem unitCurrent_exists_unique {E : List (Edge V)} (con : Connected E) (u v : V) :
    ∃ φ : V → Rat, (φ v = 0 ∧ UnitCurrent E u v φ) ∧
      ∀ ψ, (ψ v = 0 ∧ UnitCurrent E u v ψ) → ψ = φ := by
  obtain ⟨φ,hv,h⟩ := unitCurrent_exists con u v
  exact ⟨φ,⟨hv,h⟩,fun _ k => unitCurrent_unique con k.2 h k.1 hv⟩

/-! ## Canonical solutions and transfer of unit currents -/

noncomputable def voltage {E : List (Edge V)} (con : Connected E)
    (u v : V) : V → Rat :=
  Classical.choose (unitCurrent_exists con u v)

theorem voltage_zero {E : List (Edge V)} (con : Connected E) (u v : V) :
    voltage con u v v = 0 :=
  (Classical.choose_spec (unitCurrent_exists con u v)).1

theorem voltage_current {E : List (Edge V)} (con : Connected E) (u v : V) :
    UnitCurrent E u v (voltage con u v) :=
  (Classical.choose_spec (unitCurrent_exists con u v)).2

noncomputable def resistance {E : List (Edge V)} (con : Connected E)
    (u v : V) : Rat := voltage con u v u

noncomputable def hittingTime {E : List (Edge V)} (con : Connected E)
    (u v : V) : Rat :=
  Classical.choose (hitting_exists con v) u

theorem hittingTime_equation {E : List (Edge V)} (con : Connected E) (v : V) :
    Hitting E v (fun u => hittingTime con u v) :=
  Classical.choose_spec (hitting_exists con v)

theorem resistance_of_current {E : List (Edge V)} (con : Connected E)
    {u v : V} {φ : V → Rat} (f : UnitCurrent E u v φ) :
    resistance con u v = φ u - φ v := by
  have h := f (voltage con u v)
  rw [symmetry, voltage_current con u v φ, voltage_zero] at h
  unfold resistance
  grind

theorem resistance_symm {E : List (Edge V)} (con : Connected E) (u v : V) :
    resistance con u v = resistance con v u := by
  rw [resistance_of_current con (opposite (voltage_current con u v))]
  unfold resistance reversed
  rw [voltage_zero]
  grind

theorem resistance_nonneg {E : List (Edge V)} (con : Connected E) (u v : V) :
    0 ≤ resistance con u v :=
  nonnegative con (voltage_current con u v) (voltage_zero con u v) u

theorem commute_canonical {E : List (Edge V)} (con : Connected E) (u v : V) :
    hittingTime con u v + hittingTime con v u =
      2 * (E.length : Rat) * resistance con u v :=
  commute (H := fun i => hittingTime con i v) (J := fun i => hittingTime con i u)
    (hittingTime_equation con v) (hittingTime_equation con u)
    (voltage_current con u v) (voltage_zero con u v)

theorem max_bound_canonical {E : List (Edge V)} (con : Connected E)
    {u v : V} {k : Nat} (routes : Routes u v k E) :
    max (hittingTime con u v) (hittingTime con v u) ≤
      2 * (E.length : Rat) * resistance con u v -
      (k : Rat)^2 * (resistance con u v)^2 :=
  max_bound (H := fun i => hittingTime con i v) (J := fun i => hittingTime con i u)
    con routes (hittingTime_equation con v) (hittingTime_equation con u)
    (voltage_current con u v) (voltage_zero con u v)

theorem transfer {E : List (Edge V)} (con : Connected E) (u v x y : V) :
    voltage con u v x - voltage con u v y =
    voltage con x y u - voltage con x y v := by
  rw [← voltage_current con x y (voltage con u v), symmetry,
    voltage_current con u v (voltage con x y)]

/-! ## Foster's identity

For every vertex z use the current from z to a common root o and the
indicator of z. Summing by vertices first gives each edge resistance by
reciprocity. Summing by edges first gives one at each nonroot vertex.
-/
namespace Foster

def total {W : Type} (xs : List W) (f : W → Rat) := (xs.map f).sum

theorem cons {W : Type} (x : W) (xs : List W) (f : W → Rat) :
    total (x :: xs) f = f x + total xs f := by
  simp [total]

theorem sub {W : Type} (xs : List W) (f g : W → Rat) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    rw [cons, cons, cons, ih]
    grind

theorem add {W : Type} (xs : List W) (f g : W → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    rw [cons, cons, cons, ih]
    grind

theorem swap (E : List (Edge V)) (vs : List V) (f : Edge V → V → Rat) :
    sumE E (fun e => total vs (f e)) = total vs (fun z => sumE E (fun e => f e z)) := by
  induction E with
  | nil =>
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      rw [cons]
      simp [sumE, total, Rat.zero_add] at *
      exact ih
  | cons e E ih =>
    rw [sum_cons, ih]
    simp only [sum_cons]
    exact (add vs (f e) (fun z => sumE E (fun j => f j z))).symm

theorem eval [DecidableEq V] (vs : List V) (nd : vs.Nodup) (f : V → Rat) (x : V) :
    total vs (fun z => f z * atVertex z x) = if x ∈ vs then f x else 0 := by
  induction vs with
  | nil => simp [total]
  | cons y vs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [cons, ih rest]
    by_cases eq : x = y
    · subst y
      simp [atVertex,fresh] <;> grind
    · simp [atVertex,eq] <;> grind

theorem diff [DecidableEq V] (vs : List V) (nd : vs.Nodup) (all : ∀ x, x ∈ vs)
    (f : V → Rat) (x y : V) :
    total vs (fun z => f z * (atVertex z x - atVertex z y)) = f x - f y := by
  have eq : (fun z => f z * (atVertex z x - atVertex z y)) =
      (fun z => f z * atVertex z x - f z * atVertex z y) := by
    funext z
    grind
  rw [eq, sub vs (fun z => f z * atVertex z x) (fun z => f z * atVertex z y),
    eval vs nd, eval vs nd, ite_eq_left (all x), ite_eq_left (all y)]

theorem per_edge [DecidableEq V] {E : List (Edge V)} (con : Connected E)
    (vs : List V) (nd : vs.Nodup) (all : ∀ x, x ∈ vs) (o : V) (e : Edge V) :
    resistance con e.1 e.2 =
    total vs (fun z => test (voltage con z o) (atVertex z) e) := by
  let f := fun z => voltage con e.1 e.2 z - voltage con e.1 e.2 o
  have eq : (fun z => test (voltage con z o) (atVertex z) e) =
      (fun z => f z * (atVertex z e.1 - atVertex z e.2)) := by
    funext z
    unfold test f
    rw [transfer con z o]
  rw [eq, diff vs nd all f e.1 e.2]
  unfold resistance f
  rw [voltage_zero]
  grind

theorem vertex_total [DecidableEq V] (vs : List V) (nd : vs.Nodup) (o : V)
    (mem : o ∈ vs) :
    total vs (fun z => atVertex z z - atVertex z o) = (vs.length : Rat) - 1 := by
  have first : total vs (fun z => atVertex z z) = (vs.length : Rat) := by
    clear nd mem
    induction vs with
    | nil => simp [total] <;> grind
    | cons x xs ih =>
      rw [cons, ih, List.length_cons]
      simp [atVertex] <;> grind
  have second := eval vs nd (fun _ => 1) o
  simp only [Rat.one_mul,ite_eq_left mem] at second
  rw [sub vs (fun z => atVertex z z) (fun z => atVertex z o), first, second]

end Foster

theorem foster {E : List (Edge V)} (con : Connected E)
    (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs) (o : V) :
    sumE E (fun e => resistance con e.1 e.2) = (vs.length : Rat) - 1 := by
  classical
  let f := fun (e : Edge V) (z : V) => test (voltage con z o) (atVertex z) e
  have eq : (fun e : Edge V => resistance con e.1 e.2) =
      (fun e => Foster.total vs (f e)) :=
    funext (Foster.per_edge con vs nd all o)
  rw [eq, Foster.swap E vs f]
  have id : (fun z => sumE E (fun e => f e z)) =
      (fun z => atVertex z z - atVertex z o) :=
    funext (fun z => voltage_current con z o (atVertex z))
  rw [id, Foster.vertex_total vs nd o (all o)]

#print axioms hitting_exists_unique
#print axioms unitCurrent_exists_unique
#print axioms max_bound_canonical
#print axioms foster
end Lollipop.Network

