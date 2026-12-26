/-
  Convert deficits 0 and 1 into Boolean adjacency predicates on the
  original labelled graph. Only the edge indicator is counted.
-/
import AssemblyLarge
import AssemblyModel
namespace Lollipop.Assembly.Forest
open Network Local Graph
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}

theorem link_eq (g : Census.Valid A vs) (b : Piece (edges A vs)) {i j : V}
    (hi : i ∈ b.ports) (hj : j ∈ b.ports) (ne : i ≠ j) :
    total (edges A vs) (link b i j) = if A i j then 1 else 0 := by
  split
  · next h =>
    have edge := (adj_table g i j).mpr h
    have cap := projected_simple (simple_edges g) b ne
    have nn (e : Edge V) : 0 ≤ link b i j e := by
      unfold link pin mark
      split <;> split <;> split <;> split <;> grind
    apply Rat.le_antisymm cap
    obtain ⟨e,he,eq⟩ := pick_edge edge
    have t := one_member _ nn he
    have val : link b i j e = 1 := by
      rcases eq with rfl|rfl <;> simp [link,pin,mark,b.fixes _ hi,b.fixes _ hj,ne,ne.symm] <;> grind
    rw [val] at t
    exact t
  · next h =>
    have none : ¬ Adj (edges A vs) i j := fun e => h ((adj_table g i j).mp e)
    rw [← sum_zero (edges A vs)]
    apply sum_congr
    intro e he
    have bad : ¬((e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i)) := by
      intro h
      apply none
      rcases h with ⟨x,y⟩|⟨x,y⟩
      · left; rw [← x,← y];exact he
      · right; rw [← x,← y];exact he
    have := b.retract e he
    unfold link pin mark
    grind (splits := 15)

omit [DecidableEq V] in
theorem off_equal (xs : List V) (nd : xs.Nodup) {f g : V → V → Rat}
    (eq : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → f i j = g i j) : pairs f xs = pairs g xs := by
  apply Rat.le_antisymm <;> apply pair_le_off _ nd <;> intro i hi j hj ne <;>
    rw [eq i hi j hj ne] <;> exact Rat.le_refl

theorem missing_sum (g : Census.Valid A vs) (b : Piece (edges A vs)) :
    pairs (fun i j => if A i j then 0 else 1) b.ports = missing b := by
  have eq : edgeCount b = pairs (fun i j => if A i j then 1 else 0) b.ports := by
    have w := weighted_edges b (fun _ _ => 1) (by intros; rfl)
    have l : edgeCount b = total (edges A vs) (fun e => keeps b e * 1) := by
      apply sum_congr;intro e _;grind
    rw [l,w]
    apply off_equal _ b.distinct
    intro i hi j hj ne
    rw [link_eq g b hi hj ne]
    grind
  have zero : (fun i j => if A i j then (0:Rat) else 1) =
      (fun i j => (1:Rat) - (if A i j then 1 else 0)) := by
    funext i j
    split <;> grind
  rw [zero,pair_sub _ (fun _ _ => 1) (fun i j => if A i j then 1 else 0),← eq]
  have := pair_constant b.ports 1
  unfold missing choose rank width
  grind

omit [DecidableEq V] in
theorem detect (xs : List V) (f : V → V → Rat) (sym : ∀ i j, f i j = f j i)
    (nn : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ f i j) (diag : ∀ i, f i i = 0)
    (zero : pairs f xs = 0) : ∀ i ∈ xs, ∀ j ∈ xs, f i j = 0 := by
  have t := twice_pairs xs f diag sym
  rw [zero] at t
  have h (i : V) (hi : i ∈ xs) := sum_ge xs (f i) (nn i hi)
  have e := (sum_ge xs (fun i => total xs (f i)) (fun i hi => (h i hi).1)).2 (by grind)
  exact fun i hi => (h i hi).2 (e i hi)

theorem missing_description (g : Census.Valid A vs) (b : Piece (edges A vs))
    (f : V → V → Rat) (sym : ∀ i j, f i j = f j i)
    (lower : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → f i j ≤ if A i j then 0 else 1)
    (count : pairs f b.ports = missing b) :
    ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → (if A i j then (0:Rat) else 1) = f i j := by
  let w := fun i j => if i = j then 0 else (if A i j then 0 else 1) - f i j
  have s : ∀ i j, w i j = w j i := by
    intro i j; unfold w; rw [g.sym i j,sym i j]; grind
  have nn : ∀ i ∈ b.ports, ∀ j ∈ b.ports, 0 ≤ w i j := by
    intro i hi j hj
    unfold w
    split
    · exact Rat.le_refl
    · have := lower i hi j hj (by assumption); grind
  have eq : pairs w b.ports = 0 := by
    have h : pairs w b.ports = pairs (fun i j => (if A i j then 0 else 1) - f i j) b.ports :=
      off_equal _ b.distinct (by intro i _ j _ ne; simp [w,ne])
    rw [h,pair_sub _ (fun i j => if A i j then 0 else 1) f,missing_sum g,count]
    grind
  intro i hi j hj ne
  have z := detect _ w s nn (by intro k; simp [w]) eq i hi j hj
  simp only [w,ite_eq_right ne] at z
  grind

theorem zero_missing (g : Census.Valid A vs) (b : Piece (edges A vs)) (zero : missing b = 0) :
    ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → A i j = true := by
  have c : pairs (fun _ _ => 0) b.ports = missing b := by have := pair_constant b.ports 0; grind
  have h := missing_description g b _ (by intros; rfl)
    (by intro i _ j _ _; split <;> grind) c
  intro i hi j hj ne
  have := h i hi j hj ne
  split at this <;> grind

theorem one_missing (g : Census.Valid A vs) (b : Piece (edges A vs)) (one : missing b = 1) :
    ∃ z ∈ b.ports, ∃ r ∈ b.ports, z ≠ r ∧ ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
      (A i j = true ↔ ¬((i=z ∧ j=r) ∨ (i=r ∧ j=z))) := by
  have ex : ∃ z ∈ b.ports, ∃ r ∈ b.ports, z ≠ r ∧ A z r ≠ true := by
    apply Classical.byContradiction
    intro no
    have eq : pairs (fun i j => if A i j then 0 else 1) b.ports = pairs (fun _ _ => 0) b.ports := by
      apply off_equal _ b.distinct
      intro i hi j hj ne
      split
      · rfl
      · exact False.elim (no ⟨i,hi,j,hj,ne,by assumption⟩)
    rw [missing_sum g] at eq
    have := pair_constant b.ports 0
    grind
  obtain ⟨z,hz,r,hr,ne,off⟩ := ex
  let k := fun i j => mark z i * mark r j
  let f := fun i j => k i j + k j i
  have diag : ∀ i, k i i = 0 := by intro i; unfold k mark; grind
  have cnt : pairs f b.ports = missing b := by
    unfold f
    rw [← double_sum _ k diag,one]
    have row (i : V) : total b.ports (k i) = mark z i := by
      unfold k
      rw [total_scalar _ _ (mark r),mark_total _ b.distinct,ite_eq_left hr]
      grind
    rw [sum_congr b.ports (fun i _ => row i),mark_total _ b.distinct,ite_eq_left hz]
  have lo : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → f i j ≤ if A i j then 0 else 1 := by
    intro i _ j _ _
    have := g.sym z r
    unfold f k mark
    split <;> split <;> split <;> split <;> split <;> grind
  have h := missing_description g b f (by intro i j; unfold f; grind) lo cnt
  refine ⟨z,hz,r,hr,ne,?_⟩
  intro i hi j hj nij
  have := h i hi j hj nij
  unfold f k mark at this
  grind (splits := 15)

#print axioms Lollipop.Assembly.Forest.zero_missing
#print axioms Lollipop.Assembly.Forest.one_missing
end Lollipop.Assembly.Forest
