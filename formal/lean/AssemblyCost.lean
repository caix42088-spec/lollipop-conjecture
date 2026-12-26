/-
  The local charge in (5). Tests constant on each fibre account for
  excursions outside the block. Neither a lower bound on directed
  hitting times nor the max-segment cost is an input to this proof.
-/
import Assembly
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 1800000
variable {V A : Type} {E : List (Edge V)}

private theorem add_le {a b c d : Rat} (x : a ≤ b) (y : c ≤ d) : a+c ≤ b+d := by grind
private theorem eqle {a b : Rat} (x : a = b) : a ≤ b := by grind

theorem sum_le_on (xs : List A) {f g : A → Rat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [cons_total,cons_total]
    exact add_le (h x List.mem_cons_self) (ih (fun y hy => h y (by simp [hy])))

theorem pair_le_on (xs : List A) {f g : A → A → Rat} (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y ≤ g x y) :
    pairs f xs ≤ pairs g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [pairs,pairs]
    exact add_le (sum_le_on xs (fun y hy => h x List.mem_cons_self y (by simp [hy])))
      (ih (fun i hi j hj => h i (by simp [hi]) j (by simp [hj])))

theorem pair_eq_on (xs : List A) {f g : A → A → Rat} (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y = g x y) :
    pairs f xs = pairs g xs :=
  Rat.le_antisymm (pair_le_on xs (fun i hi j hj => eqle (h i hi j hj)))
    (pair_le_on xs (fun i hi j hj => eqle (h i hi j hj).symm))

theorem min_on (xs : List A) (f : A → Rat) (x : A) (hx : x ∈ xs) :
    ∃ i ∈ xs, ∀ j ∈ xs, f i ≤ f j := by
  induction xs generalizing x with
  | nil => simp at hx
  | cons i xs ih =>
    by_cases h : ∀ j ∈ xs, f i ≤ f j
    · refine ⟨i,List.mem_cons_self,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hc
      · exact Rat.le_refl
      · exact h j hc
    · have ex : ∃ j ∈ xs, ¬f i ≤ f j := by
        apply Classical.byContradiction
        intro no
        exact h (fun j hj => Classical.byContradiction (fun k => no ⟨j,hj,k⟩))
      obtain ⟨y,hy,lt⟩ := ex
      obtain ⟨j,hj,le⟩ := ih y hy
      refine ⟨j,List.mem_cons_of_mem i hj,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · have := le y hy; grind
      · exact le k hk

variable [DecidableEq V]
def pin (b : Piece E) (i x : V) := mark (b.proj x) i

def link (b : Piece E) (i j : V) (e : Edge V) : Rat :=
  pin b i e.1 * pin b j e.2 + pin b i e.2 * pin b j e.1

def internalDegree (b : Piece E) (i : V) : Rat :=
  total E (fun e => (pin b i e.1 - pin b i e.2)^2)

def volume (b : Piece E) (i : V) := total E (weight (pin b i))

theorem degree_volume (b : Piece E) (i : V) :
    internalDegree b i ≤ volume b i := by
  apply sum_le_on
  intro e _
  unfold pin mark weight
  split <;> split <;> grind

variable (H : V → V → Rat)

theorem cut_test (hit : Solves E H) (b : Piece E) {i j : V}
    (hj : j ∈ b.ports) (hne : i ≠ j) :
    volume b i = total E (test (fun x => H x j) (pin b i)) := by
  have zero : pin b i j = 0 := by
    unfold pin mark
    rw [b.fixes j hj]
    split <;> grind
  exact ((hit j).2 _ zero).symm

theorem cut_edge_le (hit : Solves E H) (b : Piece E) {i j : V} (hne : i ≠ j)
    (lo : ∀ k ∈ b.ports, k ≠ j → H i j ≤ H k j) (e : Edge V) (he : e ∈ E) :
    test (fun x => H x j) (pin b i) e ≤ H i j * link b i j e := by
  have diag : H j j = 0 := (hit j).1
  have a := lo _ (b.port e.1)
  have c := lo _ (b.port e.2)
  unfold test link pin mark
  rcases b.retract e he with q|⟨u,v⟩
  · rw [q]
    split <;> split <;> grind
  · rw [u] at a
    rw [v] at c
    rw [u,v]
    split <;> split <;> split <;> split <;> grind

/-- The degree hypothesis counts only edges touching the port that
    survive projection. The simple-graph hypothesis excludes parallel edges. -/
theorem lower (hit : Solves E H) (b : Piece E) {δ : Rat}
    (positive : 0 < δ) (degree : ∀ i ∈ b.ports, δ ≤ internalDegree b i)
    (simple : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → total E (link b i j) ≤ 1)
    {x j : V} (hx : x ∈ b.ports) (hj : j ∈ b.ports) (hne : x ≠ j) :
    δ ≤ H x j := by
  let xs := b.ports.filter (fun i => i != j)
  have mem (i : V) : i ∈ xs ↔ i ∈ b.ports ∧ i ≠ j := by simp [xs]
  obtain ⟨i,hi,lo⟩ := min_on xs (fun i => H i j) x ((mem x).mpr ⟨hx,hne⟩)
  obtain ⟨port,ne⟩ := (mem i).mp hi
  have l : ∀ k ∈ b.ports, k ≠ j → H i j ≤ H k j :=
    fun k hk nk => lo k ((mem k).mpr ⟨hk,nk⟩)
  have v := Rat.le_trans (degree i port) (degree_volume b i)
  rw [cut_test H hit b hj ne] at v
  have q := Rat.le_trans v (sum_le_on E (cut_edge_le H hit b ne l))
  rw [total_scalar E (H i j) (link b i j)] at q
  have nn : 0 ≤ total E (link b i j) := by
    apply (sum_ge E _ _).1
    intro e _
    unfold link pin mark
    split <;> split <;> split <;> split <;> grind
  have ok : 0 ≤ H i j := by
    by_cases h : 0 ≤ H i j
    · exact h
    · have := Rat.mul_nonneg (show 0 ≤ -H i j by grind) nn
      grind
  have z := Rat.mul_le_mul_of_nonneg_left (simple i port j hj ne) ok
  have := l x hx hne
  grind


omit [DecidableEq V] in
theorem sum_constant (xs : List A) (c : Rat) : total xs (fun _ => c) = (xs.length:Rat)*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons_total,List.length_cons,ih]; grind

omit [DecidableEq V] in
theorem pair_constant (xs : List A) (c : Rat) :
    2*pairs (fun _ _ => c) xs = (xs.length:Rat)*((xs.length:Rat)-1)*c := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => rw [pairs,sum_constant,List.length_cons]; grind

omit [DecidableEq V] in
theorem pair_sub (xs : List A) (f g : A → A → Rat) :
    pairs (fun i j => f i j - g i j) xs = pairs f xs - pairs g xs := by
  induction xs with
  | nil => simp [pairs] <;> grind
  | cons i xs ih =>
    rw [pairs,pairs,pairs,ih,sum_sub xs (f i) (g i)]
    grind

omit [DecidableEq V] in
theorem pair_le_off (xs : List A) (no : xs.Nodup) {f g : A → A → Rat}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → f x y ≤ g x y) : pairs f xs ≤ pairs g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp no
    rw [pairs,pairs]
    exact add_le (sum_le_on xs (fun y hy => h x List.mem_cons_self y (by simp [hy]) (by grind)))
      (ih d (fun i hi j hj => h i (by simp [hi]) j (by simp [hj])))

/-- All numerical inputs concern graph parameters or effective resistance.
    The currents need only be specified on distinct pairs of ports. -/
structure Estimate (b : Piece E) where
  R : V → V → Rat
  δ : Rat
  K : Rat
  D : Rat
  M : Rat
  positive : 0 < δ
  degree : ∀ i ∈ b.ports, δ ≤ internalDegree b i
  simple : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → total E (link b i j) ≤ 1
  current : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
    ∃ φ, UnitCurrent E i j φ ∧ φ j = 0 ∧ φ i = R i j
  diag : ∀ i ∈ b.ports, R i i = 0
  kirchhoff : pairs R b.ports ≤ K
  row : ∀ i ∈ b.ports, total b.ports (R i) ≤ D
  total_exact : K = pairs R b.ports
  attained : ∃ i ∈ b.ports, D = total b.ports (R i)
  diameter : ∀ i ∈ b.ports, ∀ j ∈ b.ports, R i j ≤ M
  nonneg : 0 ≤ M

variable {b : Piece E} (u : Estimate b)

theorem pointwise (hit : Solves E H) {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports)
    (hne : i ≠ j) : W H i j ≤ 2*(E.length:Rat)*u.R i j - u.δ := by
  obtain ⟨φ,f,z,r⟩ := u.current i hi j hj hne
  have c : H i j + H j i = 2*(E.length:Rat)*φ i := commute (hit j) (hit i) f z
  have h := lower H hit b u.positive u.degree u.simple hi hj hne
  have k := lower H hit b u.positive u.degree u.simple hj hi (Ne.symm hne)
  rw [r] at c
  unfold W
  rw [Rat.max_def]
  split <;> grind

theorem row_bound (hit : Solves E H) (i : V) (hi : i ∈ b.ports) :
    total b.ports (W H i) ≤ 2*(E.length:Rat)*u.D - ((b.ports.length:Rat)-1)*u.δ := by
  let q := 2*(E.length:Rat)
  have h : total b.ports (W H i) ≤
      total b.ports (fun j => q*u.R i j - u.δ + mark i j*u.δ) := by
    apply sum_le_on
    intro j hj
    unfold mark
    split
    · subst j
      rw [u.diag i hi,Wdiag H hit i]
      grind
    · have := pointwise H u hit hi hj (by assumption)
      unfold q
      grind
  rw [total_add b.ports (fun j => q*u.R i j - u.δ) (fun j => mark i j*u.δ),
      mark_sum _ b.distinct i (fun _ => u.δ),ite_eq_left hi,
      sum_sub b.ports (fun j => q*u.R i j) (fun _ => u.δ),sum_constant,
      total_scalar b.ports q (u.R i)] at h
  have nq : 0 ≤ q := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left (u.row i hi) nq
  change _ ≤ q*u.D - _
  grind

def choose (r : Rat) := r*(r-1)/2

theorem pair_bound (hit : Solves E H) :
    pairs (W H) b.ports ≤ 2*(E.length:Rat)*u.K - choose b.ports.length*u.δ := by
  let q := 2*(E.length:Rat)
  have h : pairs (W H) b.ports ≤ pairs (fun i j => q*u.R i j - u.δ) b.ports :=
    pair_le_off _ b.distinct (fun _ hi _ hj ne => pointwise H u hit hi hj ne)
  rw [pair_sub b.ports (fun i j => q*u.R i j) (fun _ _ => u.δ),pairs_scalar _ q u.R] at h
  have c := pair_constant b.ports u.δ
  have nq : 0 ≤ q := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left u.kirchhoff nq
  change _ ≤ q*u.K - _
  unfold choose
  grind

theorem entry_bound (hit : Solves E H) {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    W H i j ≤ 2*(E.length:Rat)*u.M := by
  have nq : 0 ≤ 2*(E.length:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  by_cases h : i = j
  · subst j
    rw [Wdiag H hit i]
    exact Rat.mul_nonneg nq u.nonneg
  · have := pointwise H u hit hi hj h
    have := Rat.mul_le_mul_of_nonneg_left (u.diameter i hi j hj) nq
    have := u.positive
    grind


def base (q h t K D δ : Rat) := q*(K+t*D) - δ*(choose (h+1)+t*h)

/-- Equation (5) with actual fibre sizes. No bound on the sum of
    segment costs, on the rows of W, or on W itself is assumed. -/
theorem routed_bound (hit : Solves E H) (vs : List V) (z : V → Rat)
    (counts : ∀ i ∈ b.ports, mass vs b i = 1+z i)
    (nn : ∀ i ∈ b.ports, 0 ≤ z i) (h t : Rat)
    (size : (b.ports.length:Rat) = h+1) (extra : total b.ports z = t) :
    routed H vs b ≤ base (2*E.length) h t u.K u.D u.δ +
      (2*E.length)*u.M*pairs (fun i j => z i*z j) b.ports := by
  let w := fun i j => W H (b.proj i) (b.proj j)
  let y := fun i => z (b.proj i)
  have eq : pairs w b.ports = pairs (W H) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold w
    rw [b.fixes _ hi,b.fixes _ hj]
  have p := pair_bound H u hit
  rw [← eq] at p
  have r : ∀ i, total b.ports (w i) ≤
      2*(E.length:Rat)*u.D - ((b.ports.length:Rat)-1)*u.δ := by
    intro i
    have e : total b.ports (w i) = total b.ports (W H (b.proj i)) :=
      sum_congr _ (by intro j hj; unfold w; rw [b.fixes j hj])
    rw [e]
    exact row_bound H u hit _ (b.port i)
  have k := local_bound b.ports w y (fun _ => Wdiag H hit _) (fun _ _ => Wsym H _ _)
    (fun i => nn _ (b.port i)) p r (fun i j => entry_bound H u hit (b.port i) (b.port j))
  have c : routed H vs b = pairs (fun i j => (1+y i)*(1+y j)*w i j) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold y w
    rw [counts i hi,counts j hj,b.fixes i hi,b.fixes j hj]
  have cross : pairs (fun i j => y i*y j) b.ports = pairs (fun i j => z i*z j) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold y
    rw [b.fixes i hi,b.fixes j hj]
  have e : total b.ports y = total b.ports z :=
    sum_congr _ (by intro i hi; unfold y; rw [b.fixes i hi])
  rw [← c,cross,e,extra,size] at k
  unfold base
  grind

theorem bridge_hit (hit : Solves E H) (b : Piece E) {i j : V}
    (ports : ∀ k ∈ b.ports, k = i ∨ k = j)
    (hj : j ∈ b.ports) (ne : i ≠ j) (one : total E (link b i j) = 1) :
    H i j = volume b i := by
  rw [cut_test H hit b hj ne]
  have eq : total E (test (fun x => H x j) (pin b i)) =
      total E (fun e => H i j * link b i j e) := by
    apply sum_congr
    intro e he
    have z : H j j = 0 := (hit j).1
    have a := ports _ (b.port e.1)
    have c := ports _ (b.port e.2)
    unfold test link pin mark
    rcases b.retract e he with q|⟨u,v⟩
    · rw [q]
      split <;> split <;> grind
    · grind
  rw [eq,total_scalar E _ (link b i j),one]
  grind

theorem bridge_pair (hit : Solves E H) (b : Piece E) {i j : V}
    (ports : b.ports = [i,j]) (one : total E (link b i j) = 1) (vs : List V) :
    routed H vs b = mass vs b i * mass vs b j * max (volume b i) (volume b j) := by
  have ne : i ≠ j := by have d := b.distinct; simp [ports] at d; exact d
  have rev : total E (link b j i) = 1 := by
    rw [← one]
    apply sum_congr
    intro e _
    unfold link
    grind
  have a := bridge_hit H hit b (by simp [ports]) (by simp [ports]) ne one
  have c := bridge_hit H hit b (by simp [ports]) (by simp [ports]) ne.symm rev
  simp [routed,ports,pairs,total,W,a,c] <;> grind

#print axioms Lollipop.Assembly.lower
#print axioms Lollipop.Assembly.routed_bound
#print axioms Lollipop.Assembly.bridge_pair
end Lollipop.Assembly
