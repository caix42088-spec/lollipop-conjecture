/-
  Certify concentrated hitting times on the actual port list by testing
  a proposed solution of the first-step equations against the unit flow.
-/
import AssemblyMissing
namespace Lollipop.SparseCore
open Assembly Assembly.Forest Network Local Graph
set_option maxHeartbeats 2800000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs ys : List V}

theorem exact_concentrated (g : Census.Valid A vs) (b : Piece (edges A vs))
    (perm : ys.Perm b.ports) {r j : V} (hr : r ∈ b.ports) (hj : j ∈ b.ports)
    (t : Rat) (f : V → Rat) (zero : f j=0)
    (step : ∀ i ∈ ys, i ≠ j → total ys (fun x => if A i x then f i else 0) =
      total ys (fun x => if A i x then f x+1 else 0) + (if i = r then 2*t else 0))
    (i : V) (hi : i ∈ b.ports) : concentrated g.con b t r i j = f i := by
  let φ := voltage g.con i j
  let F := fun a x => if A a x then f a else (0:Rat)
  let G := fun a x => if A a x then f x+1 else (0:Rat)
  let w := fun a x => φ a*(F a x-G a x)
  have diag (a : V) : w a a=0 := by simp [w,F,G,g.diag];grind
  have row (a : V) (ha : a ∈ b.ports) :
      total b.ports (w a) = mark r a * (2*t*φ a) := by
    unfold w
    rw [total_scalar b.ports (φ a) (fun x => F a x-G a x),
      sum_sub _ (F a) (G a),← Census.total_perm perm,← Census.total_perm perm (G a)]
    by_cases h : a=j
    · subst a;unfold φ;rw [voltage_zero];grind
    have h' : total ys (F a) = total ys (G a) + (if a=r then 2*t else 0) :=
      step a (perm.mem_iff.mpr ha) h
    rw [h'];unfold mark;grind
  let W := fun a x => (φ a-φ x)*(f a-f x)-(φ a+φ x)
  have sym (a x : V) : W a x = W x a := by unfold W;grind
  have eq : pairs (fun a x => total (edges A vs) (link b a x)*W a x) b.ports =
      pairs (fun a x => w a x+w x a) b.ports := by
    apply off_equal _ b.distinct
    intro a ha x hx ne
    rw [link_eq g b ha hx ne]
    unfold w F G W
    rw [g.sym x a]
    split <;> grind
  rw [← double_sum b.ports w diag,sum_congr _ row,mark_sum _ b.distinct r (fun a => 2*t*φ a),
    ite_eq_left hr,← weighted_edges b W sym] at eq
  let ψ := fun x => f (b.proj x)
  have edge (e : Edge V) (he : e ∈ edges A vs) :
      keeps b e * W (b.proj e.1) (b.proj e.2) =
      test φ ψ e - keeps b e * weight φ e := by
    unfold W test ψ φ weight keeps
    rw [voltage_fixed g.con hi hj,voltage_fixed g.con hi hj]
    split <;> grind
  have cur : total (edges A vs) (test φ ψ) = f i := by
    rw [show total (edges A vs) (test φ ψ) = ψ i - ψ j from voltage_current g.con i j ψ]
    unfold ψ
    rw [b.fixes _ hi,b.fixes _ hj,zero];grind
  rw [sum_congr _ edge,sum_sub _ (test φ ψ) (fun e => keeps b e * weight φ e),cur] at eq
  change f i-core g.con b i j = 2*t*voltage g.con i j r at eq
  unfold concentrated
  grind

omit [DecidableEq V] in
theorem count_true (ys : List V) (f : V → Bool) :
    ((ys.map f).count true : Rat) = total ys (fun a => if f a then 1 else 0) := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [List.map_cons,List.count_cons,cons_total]
    cases h : f a <;> simp [ih,Rat.natCast_add] <;> grind

theorem two_neighbors (g : Census.Valid A vs) (b : Piece (edges A vs)) (atom : Atom b)
    (large : 2 ≤ width b) (perm : ys.Perm b.ports) (i : V) (hi : i ∈ ys) :
    2 ≤ (ys.map (A i)).count true := by
  have hi' := perm.mem_iff.mp hi
  obtain ⟨x,hx,nx⟩ := another b.distinct atom.1 i
  obtain ⟨y,hy,ny,_,ey⟩ := next_port atom large hi' hx (Ne.symm nx)
  obtain ⟨z,hz,_,nz,ez⟩ := next_port atom large hi' hy (Ne.symm ny)
  let f := fun a => if A i a then (1:Rat) else 0
  have le := two_members (f:=f) b.ports (by intro; unfold f;split <;> grind) hz hy nz
  apply Rat.natCast_le_natCast.mp
  rw [count_true,Census.total_perm perm]
  have fy : f y = 1 := ite_eq_left ((adj_table g i y).mp ey)
  have fz : f z = 1 := ite_eq_left ((adj_table g i z).mp ez)
  change (2:Rat) ≤ total b.ports f
  grind

#print axioms exact_concentrated
#print axioms two_neighbors
end Lollipop.SparseCore
