/-
  Rank-zero branch induction. The proof records the actual bridge cuts,
  so equality detects a single path and the outward gain survives the
  sum over the complete set of graph pairs.
-/
import AssemblyMerges
namespace Lollipop.Assembly.Forest
open Network Local Blocks
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V} {D : Law}
  {b d : Piece E} {r v : V} {P : Rat → Rat} {t γ : Rat}
  {con : Connected E} {bs cs : List (Piece E)} {ms ns : Joins}

theorem first_edge (simple : Simple E) (par : Parameters E vs D)
    (sch : Schedule E vs P t γ) (rad : Radial b r) (s : Sub d b)
    (order : d.ports = [r,v]) (hv : v ∈ d.ports)
    (zero : rank (branch con s v hv) = 0) (fit : width (branch con s v hv)+1 ≤ t) :
    routed (hittingTime con) vs d =
      P (width (branch con s v hv)+1)-P (width (branch con s v hv)) ∧
    (γ ≠ 0 → γ ≤ hittingTime con r v-hittingTime con v r) := by
  let a := width (branch con s v hv)
  have hr : r ∈ d.ports := by simp [order]
  have ne : r ≠ v := by have nd := d.distinct; simp [order] at nd; exact nd
  have one := bridge_one con simple d order
  have rev : total E (link d v r) = 1 := by
    rw [← one]
    apply sum_congr
    intro e _
    unfold link
    grind
  have hit : Solves E (hittingTime con) := hittingTime_equation con
  have vr : volume d v = 2*a+1 := volume_child con s hv simple rad order zero
  have rr : volume d r = 2*(E.length:Rat)-2*a-1 := by
    have := (two_ports d order).2
    grind
  have nv : mass vs d v = a+1 := by
    unfold a
    rw [branch_width,branch_mass con s rad hr par.nd par.all ne.symm]
    grind
  have nr : mass vs d r = (vs.length:Rat)-1-a := by
    have m := all_mass vs d
    rw [order,cons_total,cons_total] at m
    change mass vs d r + (mass vs d v + 0) = _ at m
    grind
  constructor
  · have m := sch.step a (width_integral (branch_root con s hv))
      (width_nonneg (branch_root con s hv)) fit
    rw [bridge_pair _ hit d order one vs,nr,nv,rr,vr,m,Rat.mul_comm ((vs.length:Rat)-1-a) (a+1)]
    congr 1
    rw [Rat.max_def,Rat.max_def]
    split <;> split <;> grind
  · intro nz
    have l := bridge_hit _ hit d (by simp [order]) hv ne one
    have h := bridge_hit _ hit d (by simp [order]) hr ne.symm rev
    have := sch.margin.resolve_left nz
    change a+1 ≤ t at fit
    grind

theorem branch_node (simple : Simple E) (par : Parameters E vs D) (sch : Schedule E vs P t γ)
    (rad : Radial b r) (s : Sub d b) (order : d.ports = [r,v])
    (hr : r ∈ d.ports) (hv : v ∈ d.ports)
    (zero : rank (branch con s v hv) = 0) (fit : width b ≤ t)
    (l : Branches con vs P (branch con s r hr) r t γ bs ms)
    (j : Branches con vs P (branch con s v hv) v t γ cs ns) :
    Branches con vs P b r t γ (bs++d::cs)
      (meld (width (branch con s r hr)) (width (branch con s v hv)+1) (ms++ns)) := by
  let u := branch con s r hr
  let w := branch con s v hv
  have balance : width u+(width w+1) = width b := bridge_width con s hr hv order
  have un : 0 ≤ width u := width_nonneg (branch_root con s hr)
  have wn : 0 ≤ width w := width_nonneg (branch_root con s hv)
  have ne : r ≠ v := by have nd := d.distinct; simp [order] at nd; exact nd
  have fit' : width w+1 ≤ t := by grind
  obtain ⟨cost,adv⟩ := first_edge simple par sch rad s order hv zero fit'
  refine ⟨?_,?_,?_,?_⟩
  · have c : Bill con vs P t (d::cs) ns (width w+1) := by
      refine ⟨j.bill.valid,?_,?_⟩
      · rw [cons_total,cost]
        have := j.bill.exactCost
        unfold w
        grind
      · have cap : total ns prod ≤ choose (width w) := j.bill.cap
        unfold choose at *
        grind
    rw [← balance]
    exact bill_join sch l.bill c (width_integral (branch_root con s hr))
      (add_count (width_integral (branch_root con s hv)) one_count) un (by grind) (by grind)
  · intro e he
    rw [sum_append',l.cover e he,cons_total,j.cover e he,branch_edge con s hr he,branch_edge con s hv he]
    have p := d.port e.1
    rw [order] at p
    unfold mark
    split <;> split <;> grind
  · intro nz x hx y
    rw [join_steps,bridge_steps]
    have dx : d.proj x = r := by
      have := compose con s x
      have := d.fixes _ hr
      grind
    have ux : u.proj x = r := by simp [u,branch,dx,hx]
    have wx : w.proj x = v := by simp [w,branch,dx,ne]
    have a := l.direction nz x ux y
    have c := j.direction nz x wx y
    have dy := d.port y
    rw [order] at dy
    have nn := sch.nn
    rcases List.mem_cons.mp dy with dy|dy
    · have uy : u.proj y = b.proj y := by simp [u,branch,dy]
      rw [dx,dy]
      change (if u.proj y = r then 0 else γ) ≤ _ at a
      rw [uy] at a
      split at c <;> grind
    · have dy' : d.proj y = v := by simpa using dy
      rw [dx,dy']
      have := adv nz
      split at a <;> split at c <;> grind
  · intro z
    change meld (width u) (width w+1) (ms++ns) = [] at z
    unfold meld at z
    split at z
    · next h =>
      have zz : width u = 0 := by grind
      obtain ⟨xs,path⟩ := j.tight (List.append_eq_nil_iff.mp z).2
      exact ⟨_,join_limb con s hr hv order simple zz path⟩
    · simp at z

theorem bridge_list (con : Connected E) (simple : Simple E) (par : Parameters E vs D)
    (sch : Schedule E vs P t γ) (b : Piece E) (r : V)
    (rad : Radial b r) (zero : rank b = 0) (fit : width b ≤ t) :
    ∃ bs ms, Branches con vs P b r t γ bs ms := by
  by_cases big : 2 ≤ b.ports.length
  · obtain ⟨d,is,s,order,atom⟩ := ordered con rad.1 big
    have hr : r ∈ d.ports := by simp [order]
    obtain ⟨_,ranks,n⟩ := split_zero con simple par rad zero s hr atom
    obtain ⟨v,eq⟩ : ∃ v, d.ports = [r,v] := by
      rw [order] at n ⊢
      cases is with
      | nil => simp at n
      | cons v ys =>
        simp at n
        exact ⟨v,by rw [n]⟩
    have hv : v ∈ d.ports := by simp [eq]
    have balance := bridge_width con s hr hv eq
    have a := width_nonneg (branch_root con s hr)
    have c := width_nonneg (branch_root con s hv)
    obtain ⟨bs,ms,l⟩ := bridge_list con simple par sch _ r (branch_radial con s hr rad hr)
      (ranks r hr) (by grind)
    obtain ⟨cs,ns,j⟩ := bridge_list con simple par sch _ v (branch_radial con s hv rad hr)
      (ranks v hv) (by grind)
    exact ⟨_,_,branch_node simple par sch rad s eq hr hv (ranks v hv) fit l j⟩
  · have eq (x : V) : b.proj x = r := by
      apply Classical.byContradiction
      intro h
      exact big (distinct_two (b.port x) rad.1 h)
    have len : b.ports.length = 1 := by have := List.length_pos_of_mem rad.1; omega
    have w : width b = 0 := by rw [width,len]; grind
    refine ⟨[],[],⟨by simp,?_,?_⟩,?_,?_,fun _ => ⟨[],limb_empty simple rad.1 w⟩⟩
    · rw [w,sch.empty]; simp [total] <;> grind
    · rw [w]; simp [total,choose] <;> grind
    · intro e _; simp [total,keeps,eq]
    · intro _ x _ y; simp [bridgeDiff,total,eq] <;> grind
termination_by b.ports.length
decreasing_by
  · exact branch_smaller con s hr atom.1
  · exact branch_smaller con s hv atom.1

#print axioms Lollipop.Assembly.Forest.bridge_list
end Lollipop.Assembly.Forest
