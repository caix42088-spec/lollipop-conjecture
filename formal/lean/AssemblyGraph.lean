/-
  Direct application to Census.Valid graphs. The only size hypotheses
  are n ≥ 11 and 3(n-1) ≤ 2m. All block and electrical data, the
  budget law, and the selected representative are derived here.
-/
import AssemblyDiameter
import Budget
import Score
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2000000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {vs : List V} {A : V → V → Bool}

theorem no_loops (diag : ∀ i, A i i = false) (vs : List V) :
    ∀ e ∈ edges A vs, e.1 ≠ e.2 := by
  induction vs with
  | nil => simp [edges]
  | cons x xs ih =>
    intro e he
    rw [edges,List.mem_append] at he
    rcases he with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      have := (List.mem_filter.mp hy).2
      change x ≠ y
      intro eq
      subst y
      simp [diag] at this
    · exact ih e h

variable [DecidableEq V]

theorem simple_edges (g : Census.Valid A vs) : Simple (edges A vs) := by
  refine ⟨no_loops g.diag vs,?_⟩
  intro i j ne
  let f := fun x y => mark x i * mark y j
  let w := fun e : Edge V => f e.1 e.2 + f e.2 e.1
  have diag : ∀ x, f x x = 0 := by intro x; unfold f mark; grind
  have t : total vs (fun x => total vs (f x)) = 1 := by
    have h (x : V) : total vs (f x) = mark i x := by
      have eq : f x = (fun y => mark i x * mark j y) := by
        funext y
        unfold f mark
        grind
      rw [eq,total_scalar vs _ (mark j),mark_total _ g.nd,ite_eq_left (g.full j)]
      grind
    rw [sum_congr _ (fun x _ => h x),mark_total _ g.nd,ite_eq_left (g.full i)]
  rw [double_sum vs f diag] at t
  have h : sumE (edges A vs) w ≤ 1 := by
    rw [sum_edges,← t]
    apply pairs_mono
    intro x y
    cases eq : A x y
    · unfold f mark
      split <;> split <;> split <;> split <;> grind
    · exact Rat.le_refl
  have eq : (fun e : Edge V => mark e.1 i * mark e.2 j + mark e.2 i * mark e.1 j) = w := by
    funext e
    unfold w f
    grind
  rw [eq]
  exact h

omit [DecidableEq V] in
theorem row_max (con : Connected E) (b : Piece E) (atom : Atom b) :
    ∃ i ∈ b.ports, ∀ j ∈ b.ports, total b.ports (resistance con j) ≤ total b.ports (resistance con i) := by
  have h : b.ports ≠ [] := by have := atom.1; intro eq; simp [eq] at this
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨i,hi,minimum⟩ := min_on b.ports (fun j => -total b.ports (resistance con j)) x hx
  exact ⟨i,hi,fun j hj => by have := minimum j hj; grind⟩

theorem automatic (con : Connected E) (simple : Simple E) : LocalBounds E := by
  intro b atom large
  obtain ⟨i,hi,hrow⟩ := row_max con b atom
  let u : Estimate b := {
    R := resistance con
    K := Local.pairs (resistance con) b.ports
    D := total b.ports (resistance con i)
    M := width b / 3
    δ := delta b
    positive := by rw [delta,Rat.max_def]; split <;> grind
    degree := fun _ hj => degree_delta simple atom large hj
    simple := fun _ _ _ _ ne => projected_simple simple b ne
    current := fun x _ y _ _ => ⟨voltage con x y,voltage_current con x y,voltage_zero con x y,rfl⟩
    diag := fun x _ => voltage_zero con x x
    kirchhoff := Rat.le_refl
    row := hrow
    total_exact := rfl
    attained := ⟨i,hi,rfl⟩
    diameter := fun _ hx _ hy => by have := diameter con atom large hx hy; grind
    nonneg := by grind }
  refine ⟨u,rfl,rank_positive atom large,rank_cap simple b,?_⟩
  change 3*(width b / 3) ≤ width b
  grind

theorem resistance_eq (con : Connected E) (u : Estimate b)
    {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    u.R x y = resistance con x y := by
  by_cases eq : x = y
  · subst y
    exact (u.diag x hx).trans (voltage_zero con x x).symm
  · obtain ⟨φ,h,z,r⟩ := u.current x hx y hy eq
    rw [resistance_of_current con h,z,r]
    grind

theorem canonical_sums (con : Connected E) (u : Estimate b) :
    u.K = Local.pairs (resistance con) b.ports ∧
    (∃ i ∈ b.ports, u.D = total b.ports (resistance con i)) ∧
    ∀ j ∈ b.ports, total b.ports (resistance con j) ≤ u.D := by
  have row (j : V) (hj : j ∈ b.ports) :
      total b.ports (u.R j) = total b.ports (resistance con j) :=
    sum_congr _ (fun _ hy => resistance_eq con u hj hy)
  obtain ⟨i,hi,att⟩ := u.attained
  refine ⟨u.total_exact.trans ?_,⟨i,hi,att.trans (row i hi)⟩,?_⟩
  · exact pair_eq_on _ (fun x hx y hy => resistance_eq con u hx hy)
  · intro j hj
    rw [← row j hj]
    exact u.row j hj

theorem reduce {N : Nat} (g : Census.Valid A vs) (len : vs.length = N+1)
    (hn : 10 ≤ N) (dense : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat)) :
    let q := 2*((edges A vs).length:Rat)
    let L := ((edges A vs).length:Rat) - (N:Rat)
    let P := Budget.P N q
    ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree (Budget.law N q hn dense) vs bs a ∧
      Covers bs ∧ a.size = (N:Rat) ∧ rankSum a.log = L ∧ Census.HT g + debt a.log ≤ P N ∧
      ∃ b ∈ bs, Atom b ∧ Biconnected b ∧ 2 ≤ width b ∧ width b ≤ (N:Rat) ∧
        0 < rank b ∧ rank b ≤ choose (width b) ∧ rank b ≤ L ∧
        L-rank b ≤ choose ((N:Rat)-width b) ∧
        ∃ i ∈ b.ports,
          (∀ j ∈ b.ports, total b.ports (resistance g.con j) ≤ total b.ports (resistance g.con i)) ∧
          rank b*Census.HT g ≤ rank b*P N -
            L*(P (width b) - base q (width b) ((N:Rat)-width b)
              (Local.pairs (resistance g.con) b.ports) (total b.ports (resistance g.con i)) (delta b)) := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  have par := Budget.parameters g.nd g.full len hn dense
  have simpG := simple_edges g
  have bounds := automatic g.con simpG
  have cyclic : (N:Rat) < ((edges A vs).length:Rat) := by
    have := Rat.natCast_le_natCast.mpr hn
    grind
  obtain ⟨bs,a,tr,cover,sz,loss,b,hb,u,atom,ded,_,big,fit,pos,cap,lower,upper,rep⟩ :=
    graph_bound hit g.con simpG bounds par cyclic
  have rankEq := (block_loss hit g.con par tr cover sz).2
  obtain ⟨k,⟨i,hi,row⟩,mx⟩ := canonical_sums g.con u
  refine ⟨bs,a,tr,cover,sz,rankEq,loss,b,hb,atom,no_cut atom,big,fit,pos,cap,lower,upper,i,hi,?_,?_⟩
  · rw [← row]; exact mx
  · unfold value at rep
    rw [k,row,ded] at rep
    exact rep

#print axioms Lollipop.Assembly.automatic
#print axioms Lollipop.Assembly.reduce
end Lollipop.Assembly
