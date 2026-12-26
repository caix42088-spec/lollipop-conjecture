/-
  Exact decomposition at the first bridge of a rank-zero rooted piece.
  Both the segment direction and the equality case of (4) are retained.
-/
import AssemblyChain
import AssemblyDecompose
namespace Lollipop.Assembly.Forest
open Network Local Blocks
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V} {D : Law}
  {b d : Piece E} {r v : V}

omit [DecidableEq V] in
theorem width_integral {b : Piece E} {r : V} (hr : r ∈ b.ports) :
    IsCount (width b) := by
  have len : b.ports.length = b.ports.length-1+1 := by have := List.length_pos_of_mem hr; omega
  refine ⟨b.ports.length-1,?_⟩
  have := congrArg (fun i : Nat => (i:Rat)) len
  unfold width
  grind

theorem rank_nn (con : Connected E) (simple : Simple E) (par : Parameters E vs D)
    (r : V) (rad : Radial b r) : 0 ≤ rank b := by
  obtain ⟨bs,a,t,sz,cov⟩ := prepare con simple (automatic con simple) par b r rad
  have chk := assemble (H := hittingTime con) (hittingTime_equation con) con par t
  have eq : total bs edgeCount = edgeCount b := by
    unfold edgeCount
    rw [sum_swap bs E keeps]
    exact sum_congr _ cov
  rw [chk.edges,sz] at eq
  have := rank_nonneg a.log
  unfold rank
  grind

theorem width_partition (con : Connected E) (s : Sub d b)
    (L : V → Rat) (sizes : ∀ i, ∀ hi : i ∈ d.ports, L i = width (branch con s i hi)) :
    total d.ports L = width b-width d := by
  have eq : total d.ports L = total d.ports (fun i => mass b.ports d i-1) :=
    sum_congr _ (fun i hi => (sizes i hi).trans (branch_width con s hi))
  rw [eq,sum_sub d.ports (mass b.ports d) (fun _ => 1),all_mass,sum_constant]
  unfold width
  grind

theorem branch_rank_sum (d b : Piece E) :
    total d.ports (fun i => total E (fun e =>
      mark (d.proj e.1) i * (keeps b e-keeps d e)) - (mass b.ports d i-1)) = rank b-rank d := by
  let f := fun i e => mark (d.proj e.1) i * (keeps b e-keeps d e)
  rw [sum_sub _ (fun i => total E (f i)) (fun i => mass b.ports d i-1),
    sum_sub _ (mass b.ports d) (fun _ => 1),all_mass,sum_constant,
    sum_swap _ _ f]
  have h : total E (fun e => total d.ports (fun i => f i e)) =
      total E (fun e => keeps b e-keeps d e) := by
    apply sum_congr
    intro e _
    unfold f
    rw [mark_sum d.ports d.distinct _ (fun _ => keeps b e-keeps d e),ite_eq_left (d.port _)]
  rw [h,sum_sub]
  unfold rank width edgeCount
  grind

theorem split_zero (con : Connected E) (simple : Simple E) (par : Parameters E vs D)
    (rad : Radial b r) (zero : rank b = 0) (s : Sub d b) (hr : r ∈ d.ports)
    (atom : Atom d) :
    rank d = 0 ∧ (∀ i, ∀ hi : i ∈ d.ports, rank (branch con s i hi) = 0) ∧
      d.ports.length = 2 := by
  let f := fun i => total E (fun e => mark (d.proj e.1) i * (keeps b e-keeps d e)) -
    (mass b.ports d i-1)
  have eq (i : V) (hi : i ∈ d.ports) : rank (branch con s i hi) = f i := by
    rw [rank,branch_width,edgeCount]
    rw [sum_congr E (fun e he => branch_edge con s hi he)]
  have nn : ∀ i ∈ d.ports, 0 ≤ f i := by
    intro i hi
    rw [← eq i hi]
    exact rank_nn con simple par i (branch_radial con s hi rad hr)
  have all := sum_ge _ f nn
  have t : total d.ports f = rank b-rank d := branch_rank_sum d b
  have len : d.ports.length = 2 := by
    have lb := atom.1
    by_cases h : 3 ≤ d.ports.length
    · have order := Rat.natCast_le_natCast.mpr h
      have pos := rank_positive atom (by unfold width; grind)
      grind
    · omega
  have single : rank d = 0 := by
    obtain ⟨x,y,order⟩ : ∃ x y, d.ports = [x,y] := by
      generalize d.ports = xs at len ⊢
      cases xs with
      | nil => simp at len
      | cons x xs =>
        cases xs with
        | nil => simp at len
        | cons y ys =>
          simp at len
          exact ⟨x,y,by rw [len]⟩
    have one := (two_ports d order).1.trans (bridge_one con simple d order)
    rw [rank,one,width,len]
    grind
  exact ⟨single,fun i hi => (eq i hi).trans (all.2 (by grind) i hi),len⟩

variable (con : Connected E) (s : Sub d b) (hr : r ∈ d.ports) (hv : v ∈ d.ports)

theorem bridge_width (order : d.ports = [r,v]) :
    width (branch con s r hr) + (width (branch con s v hv)+1) = width b := by
  have h := all_mass b.ports d
  rw [order,cons_total,cons_total] at h
  change mass b.ports d r + (mass b.ports d v + 0) = _ at h
  rw [branch_width,branch_width,width]
  grind

theorem volume_child (simple : Simple E) (rad : Radial b r) (order : d.ports = [r,v])
    (zero : rank (branch con s v hv) = 0) :
    volume d v = 2*width (branch con s v hv)+1 := by
  have ne : v ≠ r := by have nd := d.distinct; simp [order] at nd; exact Ne.symm nd
  have one := (two_ports d order).1.trans (bridge_one con simple d order)
  have hol : volume d v = 2*edgeCount (branch con s v hv)+edgeCount d := by
    unfold volume edgeCount
    rw [← total_scalar,← total_add]
    apply sum_congr
    intro e he
    rw [branch_edge con s hv he]
    have a := d.port e.1
    have c := d.port e.2
    rw [order] at a c
    have force (x : V) (hx : d.proj x = v) : b.proj x = x := by
      have := rad.2 x
      have := compose con s x
      have := d.fixes r (by simp [order])
      grind
    have l := force e.1
    have u := force e.2
    have n := simple.1 e he
    have eq := collapse s he
    unfold weight pin mark keeps
    grind (splits := 15)
  unfold rank at zero
  rw [one] at hol
  grind


theorem join_limb (order : d.ports = [r,v]) (simple : Simple E)
    (l : width (branch con s r hr) = 0) {xs : List V}
    (c : Limb (branch con s v hv) v xs) : Limb b r (v::xs) := by
  have ne : r ≠ v := by have nd := d.distinct; simp [order] at nd; exact nd
  have left := limb_empty simple (branch_root con s hr) l
  have split (x : V) (hx : x ∈ b.ports) : x = r ∨ d.proj x = v := by
    have m := d.port x
    rw [order] at m
    rcases List.mem_cons.mp m with h|h
    · have p := (left.members x).mp ((branch_mem con s hr).mpr ⟨hx,h⟩)
      exact .inl (by simpa using p)
    · exact .inr (by simpa using h)
  have force (x : V) (hx : x ∈ b.ports) (nx : x ≠ r) :
      x ∈ (branch con s v hv).ports :=
    (branch_mem con s hv).mpr ⟨hx,(split x hx).resolve_left nx⟩
  have edge : Adj E r v := by
    have nonzero := bridge_one con simple d order
    apply Classical.byContradiction
    intro no
    have zero : total E (link d r v) = total E (fun _ => 0) := by
      apply sum_congr
      intro e he
      have bad : ¬((e.1 = r ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = r)) := by
        intro h
        apply no
        rcases h with ⟨a,b⟩|⟨a,b⟩
        · left; rw [← a,← b]; exact he
        · right; rw [← a,← b]; exact he
      have := d.retract e he
      unfold link pin mark
      grind (splits := 14)
    rw [sum_zero] at zero
    grind
  refine ⟨List.nodup_cons.mpr ⟨?_,c.nd⟩,?_,⟨edge,c.steps⟩,?_⟩
  · rw [← c.members,branch_mem con s hv,d.fixes _ hr]
    grind
  · intro x
    rw [List.mem_cons,← c.members,branch_mem con s hv]
    have h := s hr
    grind
  · intro x hx y hy adj
    have different : x ≠ y := by
      intro h
      rcases adj with a|a
      · exact simple.1 _ a h
      · exact simple.1 _ a h.symm
    have retained : d.proj x = d.proj y ∨ (d.proj x = x ∧ d.proj y = y) := by
      rcases adj with a|a
      · exact d.retract _ a
      · have rev := d.retract _ a
        simp only at rev
        grind
    by_cases a : x = r
    · have q := d.fixes _ hr
      have p := (split _ hy).resolve_left (by grind)
      have : y = v := by grind
      exact ⟨[],xs,.inl (by simp [a,this])⟩
    by_cases j : y = r
    · have q := d.fixes _ hr
      have p := (split _ hx).resolve_left (by grind)
      have : x = v := by grind
      exact ⟨[],xs,.inr (by simp [j,this])⟩
    exact (c.only _ (force _ hx a) _ (force _ hy j) adj).push r

#print axioms Lollipop.Assembly.Forest.join_limb
end Lollipop.Assembly.Forest
