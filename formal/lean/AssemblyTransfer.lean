/-
  Core terms of (VI) from the actual projection. gamma is the reserve
  already paid on the bridges of a mixed pair. The theorem is uniform
  in that reserve. At zero it bounds Assembly.routed directly.
-/
import AssemblyForest
namespace Lollipop.Assembly.Forest
open Network Local
set_option maxHeartbeats 3000000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {vs : List V}

def cross (vs : List V) (b : Piece E) :=
  pairs (fun i j => extras vs b i * extras vs b j) b.ports

def mixed (γ : Rat) (H : V → V → Rat) (i j : V) := max (H i j) (H j i - γ)
def column (b : Piece E) (γ : Rat) (H : V → V → Rat) (j : V) :=
  total b.ports (fun i => mixed γ H i j)

noncomputable def rootScore (con : Connected E) (vs : List V) (b : Piece E)
    (γ : Rat) (j : V) :=
  let H := concentrated con b (outside vs b) j
  pairs (W H) b.ports + outside vs b * column b γ H j

noncomputable def inner (con : Connected E) (b : Piece E) :=
  pairs (W (hittingTime con)) b.ports

noncomputable def linear (con : Connected E) (vs : List V) (b : Piece E) (γ : Rat) :=
  total b.ports (fun j => extras vs b j * column b γ (hittingTime con) j)

noncomputable def outer (con : Connected E) (vs : List V) (b : Piece E) :=
  pairs (fun i j => extras vs b i*extras vs b j*W (hittingTime con) i j) b.ports

noncomputable def charge (con : Connected E) (vs : List V) (b : Piece E) (γ : Rat) :=
  inner con b + linear con vs b γ + outer con vs b

theorem extras_nn (con : Connected E) (h : Single vs b) {i : V} (hi : i ∈ b.ports) :
    0 ≤ extras vs b i := (fibre_lower con h.nd h.full hi).1

theorem extras_le (con : Connected E) (h : Single vs b) {i : V} (hi : i ∈ b.ports) :
    extras vs b i ≤ outside vs b := by
  rw [← sum_extras vs b]
  have cmp : total b.ports (fun j => mark i j*extras vs b j) ≤ total b.ports (extras vs b) := by
    apply sum_le_on
    intro j hj
    have := extras_nn con h hj
    unfold mark
    split <;> grind
  rwa [mark_sum _ b.distinct i (extras vs b),ite_eq_left hi] at cmp

theorem cross_total (vs : List V) (b : Piece E) :
    total b.ports (fun j => extras vs b j * (outside vs b-extras vs b j)) =
      2*cross vs b := by
  let z := extras vs b
  let f := fun i j => z i * (z j - mark i j*z j)
  have diag : ∀ i, f i i = 0 := by intro i; simp [f,mark] <;> grind
  have rows : total b.ports (fun i => total b.ports (f i)) =
      total b.ports (fun i => z i * (outside vs b - z i)) := by
    apply sum_congr
    intro i hi
    unfold f
    rw [total_scalar b.ports (z i) (fun j => z j - mark i j*z j),
      sum_sub _ z (fun j => mark i j*z j), mark_sum _ b.distinct i z,ite_eq_left hi]
    have hz : total b.ports z = outside vs b := sum_extras vs b
    rw [hz]
  rw [double_sum _ f diag] at rows
  have eq : pairs (fun i j => f i j + f j i) b.ports =
      pairs (fun i j => 2*(z i*z j)) b.ports := by
    apply Rat.le_antisymm <;> apply pair_le_off _ b.distinct <;> intro i hi j hj ne <;>
      simp [f,mark,ne,Ne.symm ne] <;> grind
  rw [eq,pairs_scalar _ 2 (fun i j => z i*z j)] at rows
  exact rows.symm

theorem inner_average (con : Connected E) (h : Single vs b) :
    outside vs b * inner con b ≤ total b.ports (fun r =>
      extras vs b r * pairs (W (concentrated con b (outside vs b) r)) b.ports) := by
  let t := outside vs b
  let z := extras vs b
  let H := hittingTime con
  let G := concentrated con b t
  have one (i : V) (hi : i ∈ b.ports) (j : V) (hj : j ∈ b.ports) :
      t * W H i j ≤ total b.ports (fun r => z r * W (G r) i j) := by
    have a : t * H i j = total b.ports (fun r => z r*G r i j) := average con h hi hj
    have c : t * H j i = total b.ports (fun r => z r*G r j i) := average con h hj hi
    unfold W
    rw [Rat.max_def]
    split
    · rw [c]
      apply sum_le_on
      intro r hr
      apply Rat.mul_le_mul_of_nonneg_left _ (extras_nn con h hr)
      rw [Rat.max_def]
      split <;> grind
    · rw [a]
      apply sum_le_on
      intro r hr
      apply Rat.mul_le_mul_of_nonneg_left _ (extras_nn con h hr)
      rw [Rat.max_def]
      split <;> grind
  have q := pair_le_on b.ports one
  rw [pairs_scalar _ t (W H), pairs_swap b.ports b.ports (fun r i j => z r * W (G r) i j)] at q
  apply Rat.le_trans q
  apply sum_le_on
  intro r _
  rw [pairs_scalar _ (z r) (W (G r))]
  exact Rat.le_refl

theorem mixed_cap (con : Connected E) (h : Single vs b) (γ : Rat)
    {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    mixed γ (hittingTime con) i j ≤
      mixed γ (concentrated con b (outside vs b) j) i j +
      2*(outside vs b-extras vs b j)*resistance con j i := by
  have a := to_one_root con h hi hj hj
  have c := to_one_root con h hj hi hj
  rw [resistance_symm con i j] at a
  unfold mixed
  rw [Rat.max_def,Rat.max_def]
  split <;> split <;> grind

theorem column_cap (con : Connected E) (h : Single vs b) (γ : Rat)
    {j : V} (hj : j ∈ b.ports) {D : Rat} (row : total b.ports (resistance con j) ≤ D) :
    column b γ (hittingTime con) j ≤
      column b γ (concentrated con b (outside vs b) j) j +
      2*(outside vs b-extras vs b j)*D := by
  have m := sum_le_on b.ports (fun _ hi => mixed_cap con h γ hi hj)
  rw [total_add b.ports (fun i => mixed γ (concentrated con b (outside vs b) j) i j)
      (fun i => 2*(outside vs b-extras vs b j)*resistance con j i),
    total_scalar _ (2*(outside vs b-extras vs b j)) (resistance con j)] at m
  have a := extras_le con h hj
  have c := Rat.mul_le_mul_of_nonneg_left row
    (show 0 ≤ 2*(outside vs b-extras vs b j) by grind)
  unfold column
  grind

theorem linear_cap (con : Connected E) (h : Single vs b) (γ : Rat) {D : Rat}
    (row : ∀ j ∈ b.ports, total b.ports (resistance con j) ≤ D) :
    linear con vs b γ ≤
      total b.ports (fun j => extras vs b j*
        column b γ (concentrated con b (outside vs b) j) j) + 4*D*cross vs b := by
  let z := extras vs b
  let t := outside vs b
  let F := fun j => column b γ (concentrated con b t j) j
  have m : linear con vs b γ ≤
      total b.ports (fun j => z j * F j + (2*D)*(z j*(t-z j))) := by
    apply sum_le_on
    intro j hj
    have q := Rat.mul_le_mul_of_nonneg_left (column_cap con h γ hj (row j hj))
      (extras_nn con h hj)
    unfold z F t
    grind
  rw [total_add _ (fun j => z j*F j) (fun j => (2*D)*(z j*(t-z j))),
    total_scalar _ (2*D) (fun j => z j*(t-z j))] at m
  have eq : total b.ports (fun j => z j * (t-z j)) = 2*cross vs b := cross_total vs b
  rw [eq] at m
  change _ ≤ total b.ports (fun j => z j * F j) + _
  grind

theorem outer_cap (con : Connected E) (h : Single vs b) {M : Rat}
    (diam : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → resistance con i j ≤ M) :
    outer con vs b ≤ 2*(E.length : Rat)*M*cross vs b := by
  let z := extras vs b
  have eq : 2*(E.length : Rat)*M*cross vs b =
      pairs (fun i j => (2*(E.length : Rat)*M)*(z i*z j)) b.ports :=
    (pairs_scalar b.ports _ (fun i j => z i*z j)).symm
  rw [eq]
  apply pair_le_off _ b.distinct
  intro i hi j hj ne
  have a := max_bound_canonical con (con.route i j)
  have s := square (resistance con i j)
  have c := Rat.mul_le_mul_of_nonneg_left (diam i hi j hj ne)
    (show 0 ≤ 2*(E.length : Rat) by have hn : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg; grind)
  have q : W (hittingTime con) i j ≤ 2*(E.length : Rat)*M := by unfold W; grind
  rw [Rat.mul_comm (2*(E.length : Rat)*M)]
  exact Rat.mul_le_mul_of_nonneg_left q (Rat.mul_nonneg (extras_nn con h hi) (extras_nn con h hj))

theorem weighted_cap (con : Connected E) (h : Single vs b) (γ : Rat) {D M : Rat}
    (row : ∀ j ∈ b.ports, total b.ports (resistance con j) ≤ D)
    (diam : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → resistance con i j ≤ M) :
    outside vs b * charge con vs b γ ≤
      total b.ports (fun r => extras vs b r * rootScore con vs b γ r) +
      outside vs b * ((2*(E.length : Rat)*M + 4*D)*cross vs b) := by
  let t := outside vs b
  let z := extras vs b
  let I := fun r => pairs (W (concentrated con b t r)) b.ports
  let C := fun r => column b γ (concentrated con b t r) r
  have nn : 0 ≤ t := by
    unfold t
    rw [← sum_extras]
    exact (sum_ge _ _ (fun _ hr => extras_nn con h hr)).1
  have a : t * inner con b ≤ total b.ports (fun r => z r * I r) := inner_average con h
  have c : linear con vs b γ ≤ total b.ports (fun r => z r * C r) + 4*D*cross vs b :=
    linear_cap con h γ row
  have l := Rat.mul_le_mul_of_nonneg_left c nn
  have o := Rat.mul_le_mul_of_nonneg_left (outer_cap con h diam) nn
  have eq : (fun r => extras vs b r * rootScore con vs b γ r) =
      (fun r => z r * I r + t * (z r * C r)) := by
    funext r
    change z r*(I r+t*C r) = _
    grind
  rw [eq,total_add _ (fun r => z r*I r) (fun r => t*(z r*C r)),
    total_scalar _ t (fun r => z r*C r)]
  change t * (inner con b + linear con vs b γ + outer con vs b) ≤ _ + t * _
  grind

theorem transfer_bound (con : Connected E) (h : Single vs b) (γ : Rat) {D M : Rat}
    (row : ∀ j ∈ b.ports, total b.ports (resistance con j) ≤ D)
    (diam : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → resistance con i j ≤ M)
    (positive : 0 < outside vs b) :
    ∃ r ∈ b.ports, (∀ i ∈ b.ports, rootScore con vs b γ i ≤ rootScore con vs b γ r) ∧
    charge con vs b γ ≤ rootScore con vs b γ r + (2*(E.length : Rat)*M+4*D)*cross vs b := by
  have ne : b.ports ≠ [] := by
    intro empty
    have eq := sum_extras vs b
    rw [empty] at eq
    change 0 = outside vs b at eq
    grind
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b.ports ne
  obtain ⟨r,hr,lo⟩ := min_on b.ports (fun i => -rootScore con vs b γ i) x hx
  have hi : ∀ i ∈ b.ports, rootScore con vs b γ i ≤ rootScore con vs b γ r := by
    intro i mem
    have := lo i mem
    grind
  refine ⟨r,hr,hi,?_⟩
  have a : total b.ports (fun i => extras vs b i * rootScore con vs b γ i) ≤
      total b.ports (fun i => rootScore con vs b γ r * extras vs b i) := by
    apply sum_le_on
    intro i mem
    rw [Rat.mul_comm (rootScore con vs b γ r)]
    exact Rat.mul_le_mul_of_nonneg_left (hi i mem) (extras_nn con h mem)
  rw [total_scalar _ _ (extras vs b),sum_extras] at a
  have c := weighted_cap con h γ row diam
  apply Rat.le_of_mul_le_mul_left _ positive
  grind

omit [DecidableEq V] in
theorem zero_mixed (H : V → V → Rat) (i j : V) : mixed 0 H i j = W H i j := by
  unfold mixed W
  rw [show H j i - 0 = H j i by grind]

theorem charge_zero (con : Connected E) (vs : List V) (b : Piece E) :
    charge con vs b 0 = routed (hittingTime con) vs b := by
  let H := hittingTime con
  let z := extras vs b
  let w := W H
  let f := fun j i => z j * w i j
  have diag : ∀ i, f i i = 0 := by
    intro i
    have h : H i i = 0 := (hittingTime_equation con i).1
    unfold f w W
    rw [h,Rat.max_def]
    split <;> grind
  have mid : linear con vs b 0 = total b.ports (fun i => total b.ports (f i)) := by
    apply sum_congr
    intro i _
    unfold column
    simp only [zero_mixed]
    rw [← total_scalar]
  rw [double_sum _ _ diag] at mid
  unfold charge
  rw [mid]
  change pairs w b.ports + pairs _ b.ports +
    pairs (fun i j => z i*z j*w i j) b.ports = _
  rw [← pairs_add,← pairs_add]
  apply pair_eq_on
  intro i _ j _
  change w i j + (f i j + f j i) + z i*z j*w i j = mass vs b i*mass vs b j*w i j
  have a : w j i = w i j := Wsym H j i
  unfold f
  rw [a]
  unfold z extras
  grind

#print axioms inner_average
#print axioms linear_cap
#print axioms transfer_bound
#print axioms charge_zero
end Lollipop.Assembly.Forest

