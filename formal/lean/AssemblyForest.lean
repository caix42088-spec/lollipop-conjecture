/-
  A core projection and the actual numbers of edges in its fibres.
  If the whole cycle rank lies in the core then every fibre is tight:
  moving its z outside vertices changes the voltage formula by 2zφ.
-/
import AssemblyFoster
import PathWiener
namespace Lollipop.Assembly.Forest
open Local Network
set_option maxHeartbeats 2800000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {vs : List V}

def extras (vs : List V) (b : Piece E) (i : V) := mass vs b i - 1
def outside (vs : List V) (b : Piece E) := (vs.length : Rat) - b.ports.length
def hidden (b : Piece E) (i : V) (e : Edge V) :=
  (1-keeps b e) * mark (b.proj e.1) i
def fibreEdges (b : Piece E) (i : V) := total E (hidden b i)

/-- Equivalent to u=0, with no tree classification supplied. -/
structure Single (vs : List V) (b : Piece E) : Prop where
  nd : vs.Nodup
  full : ∀ x, x ∈ vs
  rank_eq : rank b = (E.length : Rat) - ((vs.length : Rat)-1)

theorem sum_extras (vs : List V) (b : Piece E) :
    total b.ports (extras vs b) = outside vs b := by
  unfold extras outside
  rw [sum_sub b.ports (mass vs b) (fun _ => 1),all_mass,sum_constant]
  grind

theorem sum_hidden (b : Piece E) :
    total b.ports (fibreEdges b) = (E.length : Rat) - edgeCount b := by
  unfold fibreEdges
  rw [sum_swap b.ports E (hidden b)]
  have eq : total E (fun e => total b.ports (fun i => hidden b i e)) =
      total E (fun e => 1-keeps b e) := by
    apply sum_congr
    intro e _
    unfold hidden
    rw [total_scalar b.ports (1-keeps b e) (mark (b.proj e.1)),
      mark_total b.ports b.distinct,ite_eq_left (b.port e.1)]
    grind
  rw [eq,sum_sub E (fun _ => 1) (keeps b),sum_constant]
  unfold edgeCount
  grind

theorem fibre_lower (con : Connected E) (nd : vs.Nodup) (full : ∀ x, x ∈ vs)
    {i : V} (hi : i ∈ b.ports) :
    0 ≤ extras vs b i ∧ extras vs b i ≤ fibreEdges b i := by
  let ys := vs.filter (fun x => b.proj x == i)
  let xs := ys.erase i
  have d : ys.Nodup := nd.sublist List.filter_sublist
  have out : i ∉ xs := d.not_mem_erase
  have mem : i ∈ ys := by simp [ys,full,b.fixes i hi]
  have len : ys.length = xs.length + 1 := by
    unfold xs
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  have card : extras vs b i = (xs.length : Rat) := by
    have c : mass vs b i = (ys.length : Rat) := mass_count vs b i
    unfold extras
    rw [c,len]
    grind
  rw [card]
  refine ⟨Rat.natCast_nonneg, Rat.le_trans (incident con xs (d.erase i) out) ?_⟩
  have inner (x : V) (hx : x ∈ xs) : b.proj x = i ∧ x ≠ i := by
    have t : x ∈ ys := List.erase_subset hx
    simp [ys] at t
    exact ⟨t.2,by grind⟩
  apply sum_le_on
  intro e he
  have l := inner e.1
  have r := inner e.2
  have h := b.retract e he
  unfold touch hidden keeps mark
  split <;> split <;> split <;> grind

theorem fibre_exact (con : Connected E) (single : Single vs b)
    {i : V} (hi : i ∈ b.ports) : fibreEdges b i = extras vs b i := by
  have nn : ∀ j ∈ b.ports, 0 ≤ fibreEdges b j - extras vs b j := by
    intro j hj
    have := (fibre_lower con single.nd single.full hj).2
    grind
  have eq : total b.ports (fun j => fibreEdges b j - extras vs b j) = 0 := by
    rw [sum_sub _ (fibreEdges b) (extras vs b),sum_hidden,sum_extras]
    have h := single.rank_eq
    unfold rank width at h
    unfold outside
    grind
  have := (sum_ge b.ports _ nn).2 eq i hi
  grind

/-- Contributions retained in the core and carried by its external masses. -/
noncomputable def core (con : Connected E) (b : Piece E) (i j : V) :=
  total E (fun e => keeps b e * weight (voltage con i j) e)

noncomputable def response (con : Connected E) (b : Piece E) (z : V → Rat) (i j : V) :=
  core con b i j + 2 * total b.ports (fun r => z r * voltage con i j r)

noncomputable def concentrated (con : Connected E) (b : Piece E) (t : Rat) (r i j : V) :=
  core con b i j + 2*t*voltage con i j r

theorem point_mass (con : Connected E) (b : Piece E) (t : Rat) (r : V)
    (hr : r ∈ b.ports) (i j : V) :
    response con b (fun v => t*mark r v) i j = concentrated con b t r i j := by
  have eq : (fun v => t*mark r v*voltage con i j v) =
      (fun v => t*(mark r v*voltage con i j v)) := by funext v; grind
  unfold response concentrated
  rw [eq,total_scalar _ t (fun v => mark r v*voltage con i j v),
    mark_sum _ b.distinct r (voltage con i j),ite_eq_left hr]
  grind

theorem weighted_fibres (b : Piece E) (φ : V → Rat) :
    total b.ports (fun r => fibreEdges b r * φ r) =
      total E (fun e => (1-keeps b e)*φ (b.proj e.1)) := by
  have eq : (fun r => fibreEdges b r * φ r) =
      (fun r => total E (fun e => φ r * hidden b r e)) := by
    funext r
    rw [total_scalar _ (φ r) (hidden b r)]
    unfold fibreEdges
    grind
  rw [eq,sum_swap _ _ (fun r e => φ r * hidden b r e)]
  apply sum_congr
  intro e _
  have id : (fun r => φ r * hidden b r e) =
      (fun r => (1-keeps b e) * (mark (b.proj e.1) r * φ r)) := by
    funext r
    unfold hidden
    grind
  rw [id,total_scalar _ (1-keeps b e) (fun r => mark (b.proj e.1) r * φ r),
    mark_sum _ b.distinct _ φ,ite_eq_left (b.port e.1)]

theorem actual_response (con : Connected E) (single : Single vs b)
    {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    hittingTime con i j = response con b (extras vs b) i j := by
  let φ := voltage con i j
  have id : total b.ports (fun r => extras vs b r*φ r) =
      total b.ports (fun r => fibreEdges b r*φ r) := by
    apply sum_congr
    intro r hr
    rw [fibre_exact con single hr]
  have hit : hittingTime con i j = sumE E (weight φ) :=
    hitting_identity (H := fun k => hittingTime con k j) (hittingTime_equation con j) (voltage_current con i j) (voltage_zero con i j)
  change hittingTime con i j =
    total E (fun e => keeps b e*weight φ e) + 2*total b.ports (fun r => extras vs b r*φ r)
  rw [hit,id,weighted_fibres,← total_scalar,← total_add]
  apply sum_congr
  intro e _
  have l : φ (b.proj e.1) = φ e.1 := voltage_fixed con hi hj _
  have r : φ (b.proj e.2) = φ e.2 := voltage_fixed con hi hj _
  unfold weight keeps
  split <;> grind

theorem transfer_mass (con : Connected E) (b : Piece E)
    (z : V → Rat) (r s : V) (hr : r ∈ b.ports) (hs : s ∈ b.ports)
    (a : Rat) (i j : V) :
    response con b (fun v => z v + a*(mark r v-mark s v)) i j =
    response con b z i j + 2*a*(voltage con i j r-voltage con i j s) := by
  let φ := voltage con i j
  have eq : (fun v => (z v + a*(mark r v-mark s v))*φ v) =
      (fun v => z v*φ v + a*(mark r v*φ v - mark s v*φ v)) := by
    funext v; grind
  unfold response
  rw [eq,total_add _ (fun v => z v*φ v) (fun v => a*(mark r v*φ v-mark s v*φ v)),
    total_scalar _ a (fun v => mark r v*φ v-mark s v*φ v),
    sum_sub _ (fun v => mark r v*φ v) (fun v => mark s v*φ v),
    mark_sum _ b.distinct r φ,mark_sum _ b.distinct s φ,
    ite_eq_left hr,ite_eq_left hs]
  unfold φ
  grind

theorem single_move (con : Connected E) (b : Piece E) (z : V → Rat)
    (r s : V) (hr : r ∈ b.ports) (hs : s ∈ b.ports) (i j : V) :
    let d := response con b (fun v => z v + 1*(mark r v-mark s v)) i j -
      response con b z i j
    (-2*resistance con i j ≤ d ∧ d ≤ 2*resistance con i j) := by
  dsimp only
  rw [transfer_mass con b z r s hr hs 1]
  have nn := nonnegative con (voltage_current con i j) (voltage_zero con i j)
  have x := nn r
  have y := nn s
  have p := voltage_upper con i j r
  have q := voltage_upper con i j s
  grind

theorem average (con : Connected E) (single : Single vs b)
    {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    outside vs b * hittingTime con i j =
      total b.ports (fun r => extras vs b r * concentrated con b (outside vs b) r i j) := by
  let t := outside vs b
  let z := extras vs b
  let φ := voltage con i j
  let c := core con b i j
  have eq : (fun r => extras vs b r * concentrated con b (outside vs b) r i j) =
      (fun r => c*z r + (2*t)*(z r * φ r)) := by
    funext r
    unfold concentrated t z φ c
    grind
  rw [actual_response con single hi hj,eq,total_add _ (fun r => c*z r) (fun r => 2*t*(z r*φ r)),
    total_scalar _ c z,total_scalar _ (2*t) (fun r => z r*φ r)]
  have sm : total b.ports z = t := sum_extras vs b
  change t*(c+2*total b.ports (fun r => z r*φ r)) = _
  rw [sm]
  grind

theorem to_one_root (con : Connected E) (single : Single vs b)
    {i j r : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) (hr : r ∈ b.ports) :
    hittingTime con i j ≤ concentrated con b (outside vs b) r i j +
      2*(outside vs b-extras vs b r)*resistance con i j := by
  let φ := voltage con i j
  let z := extras vs b
  let R := resistance con i j
  let t := outside vs b
  have nn (k : V) (hk : k ∈ b.ports) : 0 ≤ z k :=
    (fibre_lower con single.nd single.full hk).1
  have bound : total b.ports (fun k => z k*φ k) ≤
      total b.ports (fun k => φ r*z k + R*(z k - mark r k*z k)) := by
    apply sum_le_on
    intro k hk
    have l : 0 ≤ φ r := nonnegative con (voltage_current con i j) (voltage_zero con i j) r
    have a := Rat.mul_nonneg (nn k hk) l
    have h : φ k ≤ R := voltage_upper con i j k
    have q := Rat.mul_le_mul_of_nonneg_left h (nn k hk)
    unfold mark
    split
    next eq => subst k; grind
    · grind
  rw [total_add _ (fun k => φ r*z k) (fun k => R*(z k-mark r k*z k)),
    total_scalar _ (φ r) z,total_scalar _ R (fun k => z k-mark r k*z k),
    sum_sub _ z (fun k => mark r k*z k),mark_sum _ b.distinct r z,ite_eq_left hr] at bound
  have sm : total b.ports z = t := sum_extras vs b
  rw [sm] at bound
  rw [actual_response con single hi hj]
  change core con b i j + 2*total b.ports (fun k => z k*φ k) ≤
    core con b i j + 2*t*φ r + 2*(t-z r)*R
  grind

#print axioms fibre_exact
#print axioms actual_response
#print axioms single_move
#print axioms average
#print axioms to_one_root
end Lollipop.Assembly.Forest

