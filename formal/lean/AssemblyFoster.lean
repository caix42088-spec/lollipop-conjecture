/-
  Foster's identity on a projected block, using the original graph
  currents only. Weighted edge sums use the same unlabelled pair
  convention as the hitting-time index.
-/
import AssemblyGraph
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}

omit [DecidableEq V] in
theorem project_current (b : Piece E) {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports)
    {φ : V → Rat} (f : UnitCurrent E i j φ) : UnitCurrent E i j (fun x => φ (b.proj x)) := by
  intro ψ
  have eq : sumE E (test (fun x => φ (b.proj x)) ψ) =
      sumE E (test φ (fun x => ψ (b.proj x))) := by
    apply sum_congr
    intro e he
    simp only [test]
    rcases b.retract e he with h|⟨l,r⟩
    · rw [h]; grind
    · rw [l,r]
  rw [eq,f,b.fixes _ hi,b.fixes _ hj]

omit [DecidableEq V] in
theorem voltage_fixed (con : Connected E) {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports)
    (x : V) : voltage con i j (b.proj x) = voltage con i j x := by
  have q := voltage_current con i j
  have z : voltage con i j (b.proj j) = 0 := by rw [b.fixes _ hj,voltage_zero]
  exact congrFun (unitCurrent_unique con (project_current b hi hj q) q z (voltage_zero con i j)) x

theorem edge_foster (con : Connected E) (b : Piece E) (o : V) (e : Edge V) :
    resistance con (b.proj e.1) (b.proj e.2) =
      total b.ports (fun i => test (voltage con i o) (pin b i) e) ∨ e ∉ E := by
  by_cases he : e ∈ E
  · left
    rcases b.retract e he with eq|⟨l,r⟩
    · rw [eq]
      have h : (fun i => test (voltage con i o) (pin b i) e) = (fun _ => 0) := by
        funext i
        unfold test pin
        rw [eq]
        grind
      rw [h,sum_zero]
      exact voltage_zero con _ _
    · let f := fun i => voltage con e.1 e.2 i - voltage con e.1 e.2 o
      have h : (fun i => test (voltage con i o) (pin b i) e) =
          (fun i => mark (b.proj e.1) i * f i - mark (b.proj e.2) i * f i) := by
        funext i
        unfold test pin f
        rw [transfer con i o]
        grind
      rw [h,sum_sub _ (fun i => mark (b.proj e.1) i * f i) (fun i => mark (b.proj e.2) i * f i),
          mark_sum _ b.distinct _ f,mark_sum _ b.distinct _ f,ite_eq_left (b.port _),
          ite_eq_left (b.port _),l,r]
      unfold resistance f
      rw [voltage_zero]
      grind
  · exact .inr he

theorem block_foster (con : Connected E) (b : Piece E) (o : V) (ho : o ∈ b.ports) :
    total E (fun e => resistance con (b.proj e.1) (b.proj e.2)) = width b := by
  have eq := sum_congr E (fun e he => (edge_foster con b o e).resolve_right (by grind))
  rw [eq,sum_swap E b.ports (fun e i => test (voltage con i o) (pin b i) e)]
  have h : total b.ports (fun i => total E (test (voltage con i o) (pin b i))) =
      total b.ports (fun i => atVertex i i - atVertex i o) := by
    apply sum_congr
    intro i hi
    change sumE E _ = _
    rw [voltage_current con i o (pin b i)]
    unfold pin
    rw [b.fixes i hi,b.fixes o ho]
    rfl
  rw [h]
  exact Foster.vertex_total _ b.distinct _ ho

theorem weighted_link (b : Piece E) (e : Edge V) (w : V → V → Rat) (sym : ∀ i j, w i j = w j i) :
    pairs (fun i j => link b i j e * w i j) b.ports =
      keeps b e * w (b.proj e.1) (b.proj e.2) := by
  unfold keeps
  split
  · next eq =>
    have h : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → link b i j e * w i j = 0 := by
      intro i _ j _ ne
      unfold link pin mark
      rw [eq]
      split <;> split <;> grind
    have l := pair_le_off b.ports b.distinct (f := fun i j => link b i j e*w i j)
      (g := fun _ _ => 0) (fun i hi j hj ne => by rw [h i hi j hj ne]; exact Rat.le_refl)
    have r := pair_le_off b.ports b.distinct (g := fun i j => link b i j e*w i j)
      (f := fun _ _ => 0) (fun i hi j hj ne => by rw [h i hi j hj ne]; exact Rat.le_refl)
    have := pair_constant b.ports 0
    grind
  · next ne =>
    let f := fun i j => mark (b.proj e.1) i * (mark (b.proj e.2) j * w i j)
    have diag : ∀ i, f i i = 0 := by intro i; unfold f mark; split <;> split <;> grind
    have eq : (fun i j => link b i j e * w i j) = (fun i j => f i j + f j i) := by
      funext i j
      unfold link pin f
      rw [sym j i]
      grind
    rw [eq,← double_sum _ f diag]
    have row (i : V) : total b.ports (f i) = mark (b.proj e.1) i * w i (b.proj e.2) := by
      unfold f
      rw [total_scalar b.ports _ (fun j => mark (b.proj e.2) j * w i j),
        mark_sum _ b.distinct _ (w i),ite_eq_left (b.port _)]
    rw [sum_congr _ (fun i _ => row i),mark_sum _ b.distinct _ (fun i => w i (b.proj e.2)),
        ite_eq_left (b.port _)]
    grind

theorem weighted_edges (b : Piece E) (w : V → V → Rat) (sym : ∀ i j, w i j = w j i) :
    total E (fun e => keeps b e * w (b.proj e.1) (b.proj e.2)) =
      pairs (fun i j => total E (link b i j)*w i j) b.ports := by
  rw [sum_congr E (fun e _ => (weighted_link b e w sym).symm),
    ← pairs_swap b.ports E (fun e i j => link b i j e * w i j)]
  apply pair_eq_on
  intro i _ j _
  rw [Rat.mul_comm,← total_scalar]
  apply sum_congr
  intro e _
  rw [Rat.mul_comm]

theorem kirchhoff_cap (con : Connected E) (simple : Simple E) (b : Piece E)
    (o : V) (ho : o ∈ b.ports) (M : Rat)
    (cap : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → resistance con i j ≤ M) :
    pairs (resistance con) b.ports ≤ width b + (choose (width b)-rank b)*M := by
  let w := fun i j => M - resistance con i j
  have sym : ∀ i j, w i j = w j i := by intro i j; unfold w; rw [resistance_symm con i j]
  have lo : pairs (fun i j => total E (link b i j)*w i j) b.ports ≤ pairs w b.ports := by
    apply pair_le_off _ b.distinct
    intro i hi j hj ne
    have nn : 0 ≤ w i j := by have := cap i hi j hj ne; unfold w; grind
    have := Rat.mul_le_mul_of_nonneg_right (projected_simple simple b ne) nn
    grind
  rw [← weighted_edges b w sym] at lo
  have eq : (fun e => keeps b e * w (b.proj e.1) (b.proj e.2)) =
      (fun e => M * keeps b e - resistance con (b.proj e.1) (b.proj e.2)) := by
    funext e
    unfold keeps w
    split
    · next h =>
      rw [h]
      have z : resistance con (b.proj e.2) (b.proj e.2) = 0 := voltage_zero con _ _
      rw [z]; grind
    · grind
  rw [eq,sum_sub _ (fun e => M*keeps b e) (fun e => resistance con (b.proj e.1) (b.proj e.2)),
    total_scalar _ _ (keeps b),block_foster con b o ho] at lo
  unfold w at lo
  rw [pair_sub _ (fun _ _ => M) (resistance con)] at lo
  have := pair_constant b.ports M
  unfold choose rank width edgeCount at *
  grind

theorem row_cap (con : Connected E) (b : Piece E) (i : V) (hi : i ∈ b.ports) (M : Rat)
    (cap : ∀ j ∈ b.ports, i ≠ j → resistance con i j ≤ M) :
    total b.ports (resistance con i) ≤ width b * M := by
  have lo : total b.ports (resistance con i) ≤ total b.ports (fun j => M - mark i j * M) := by
    apply sum_le_on
    intro j hj
    unfold mark
    split
    · next eq =>
      subst j
      have : resistance con i i = 0 := voltage_zero con _ _
      grind
    · have := cap j hj (by assumption)
      grind
  rw [sum_sub _ (fun _ => M) (fun j => mark i j * M),
      mark_sum _ b.distinct i (fun _ => M),ite_eq_left hi,sum_constant] at lo
  unfold width
  grind

#print axioms Lollipop.Assembly.voltage_fixed
#print axioms Lollipop.Assembly.block_foster
#print axioms Lollipop.Assembly.kirchhoff_cap
#print axioms Lollipop.Assembly.row_cap
end Lollipop.Assembly
