/-
  Join the bridge lists at different ports. Their cross products add
  up to X. If the entire list of positive merges is empty then the
  whole graph outside the core is a path attached to a single port.
-/
import AssemblyBridgeList
import AssemblyRows
namespace Lollipop.Assembly.Forest
open Network Local Blocks
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V} {D : Law}
  {b : Piece E} {r : V} {P : Rat → Rat} {γ : Rat}
  {con : Connected E} {bs cs : List (Piece E)} {ms ns : Joins}

def fibre (con : Connected E) (single : Single vs b) (r : V) (hr : r ∈ b.ports) :=
  branch con (b := whole E vs single.nd single.full) (d := b) (fun x _ => single.full x) r hr

theorem fibre_info (con : Connected E) (simple : Simple E) (single : Single vs b) (hr : r ∈ b.ports) :
    let d := fibre con single r hr
    Radial d r ∧ width d = extras vs b r ∧ rank d = 0 ∧
    (∀ e ∈ E, keeps d e = hidden b r e) ∧
    (∀ x, x ∈ d.ports ↔ b.proj x = r) := by
  let d := fibre con single r hr
  have w : width d = extras vs b r := branch_width _ _ _
  have cov : ∀ e ∈ E, keeps d e = hidden b r e := by
    intro e he
    unfold d fibre
    have sb : Sub b (whole E vs single.nd single.full) := fun x _ => single.full x
    rw [branch_edge con sb hr he]
    unfold hidden
    simp [keeps,whole,simple.1 e he] <;> grind
  have eq : edgeCount d = fibreEdges b r := sum_congr E cov
  have zero : rank d = 0 := by rw [rank,eq,fibre_exact con single hr,w]; grind
  refine ⟨⟨branch_root _ _ _,?_⟩,w,zero,cov,?_⟩
  · intro x; simp [fibre,branch,whole]; grind
  · intro x; simp [fibre,branch,whole,single.full]

theorem extras_count (con : Connected E) (simple : Simple E) (single : Single vs b) (hr : r ∈ b.ports) :
    IsCount (extras vs b r) := by
  obtain ⟨h,w,_⟩ := fibre_info con simple single hr
  rw [← w]
  exact width_integral h.1

theorem sum_count (con : Connected E) (simple : Simple E) (single : Single vs b) {is : List V}
    (sub : is ⊆ b.ports) : IsCount (total is (extras vs b)) := by
  induction is with
  | nil => exact zero_count
  | cons i is ih =>
    rw [cons_total]
    exact add_count (extras_count con simple single (sub List.mem_cons_self))
      (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))

theorem paid_outside (single : Single vs b) {y : V} (hy : y ∉ b.ports) :
    1 ≤ extras vs b (b.proj y) := by
  let i := b.proj y
  have p : i ∈ b.ports := b.port y
  have ne : y ≠ i := by grind
  have nn (x : V) : 0 ≤ mark (b.proj x) i := by unfold mark; grind
  have q := two_members vs nn (single.full y) (single.full i) ne
  have z : mark (b.proj y) i = 1 := by simp [i,mark]
  have k : mark (b.proj i) i = 1 := by simp [b.fixes _ p,mark]
  rw [z,k] at q
  change 1 ≤ total vs (fun x => mark (b.proj x) i) - 1
  grind

structure Grove (con : Connected E) (single : Single vs b) (P : Rat → Rat) (γ : Rat)
    (is : List V) (bs : List (Piece E)) (ms : Joins) : Prop where
  bill : Bill con vs P (outside vs b) bs ms (total is (extras vs b))
  cover : ∀ e ∈ E, total bs (fun p => keeps p e) = total is (fun i => hidden b i e)
  gain : γ ≠ 0 → ∀ x ∈ b.ports, ∀ y, y ∉ b.ports →
    (if b.proj y ∈ is then γ else 0) ≤ bridgeDiff con bs x y
  cross_le : Local.pairs (fun i j => extras vs b i*extras vs b j) is ≤ total ms prod
  tight : ms = [] → ∀ i, ∀ hi : i ∈ b.ports, i ∈ is → ∃ xs, Limb (fibre con single i hi) i xs

theorem gather_bridges (con : Connected E) (simple : Simple E) (par : Parameters E vs D)
    (single : Single vs b) (sch : Schedule E vs P (outside vs b) γ)
    (is : List V) (nd : is.Nodup) (sub : is ⊆ b.ports) :
    ∃ bs ms, Grove con single P γ is bs ms := by
  induction is with
  | nil =>
    refine ⟨[],[],⟨by simp,?_,?_⟩,fun _ _ => rfl,?_,?_,by simp⟩
    · change 0+0 = P 0
      rw [sch.empty]; grind
    · simp [total,choose] <;> grind
    · intro _ x _ y _; simp [bridgeDiff,total] <;> grind
    · exact Rat.le_refl
  | cons r is ih =>
    have hr := sub List.mem_cons_self
    have ns := (List.nodup_cons.mp nd).2
    have ss : is ⊆ b.ports := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨cs,js,old⟩ := ih ns ss
    obtain ⟨rad,w,zero,cov,_⟩ := fibre_info con simple single hr
    have p := extras_nn con single hr
    have q := (sum_ge is (extras vs b) (fun _ h => extras_nn con single (ss h))).1
    have fit := sum_subset (r::is) b.ports (extras vs b) nd b.distinct sub (fun _ h => extras_nn con single h)
    rw [cons_total,sum_extras] at fit
    obtain ⟨bs,ms,new⟩ := bridge_list con simple par sch _ _ rad zero (by rw [w];grind)
    let a := extras vs b r
    let c := total is (extras vs b)
    refine ⟨bs++cs,meld a c (ms++js),?_,?_,?_,?_,?_⟩
    · rw [cons_total]
      have nb := new.bill
      rw [w] at nb
      exact bill_join sch nb old.bill (extras_count con simple single hr) (sum_count con simple single ss) p q fit
    · intro e he
      rw [sum_append',new.cover e he,cov e he,old.cover e he,cons_total]
    · intro nz x hx y hy
      rw [join_steps]
      have nx : (fibre con single r hr).proj x = r := by
        simp [fibre,branch,whole,b.fixes _ hx]
      have j := new.direction nz x nx y
      have k := old.gain nz x hx y hy
      have ne : y ≠ r := by grind
      have eq : (fibre con single r hr).proj y = r ↔ b.proj y ≠ r := by
        simp [fibre,branch,whole]; grind
      have := sch.nn
      split at j <;> split at k <;> split <;> grind
    · rw [Local.pairs,total_scalar is (extras vs b r) (extras vs b),
        meld_sum _ _ _ prod (by unfold prod;grind),sum_append']
      have lower : 0 ≤ total ms prod := by
        apply (sum_ge _ _ _).1
        intro z hz
        have ok := new.bill.valid z hz
        exact Rat.mul_nonneg (Rat.le_of_lt ok.2.2.1) (Rat.le_of_lt ok.2.2.2.1)
      have := old.cross_le
      change a*c+_ ≤ a*c+_
      grind
    · intro eq
      have both : ms++js = [] := by unfold meld at eq; split at eq <;> simp_all only [List.cons_ne_nil]
      obtain ⟨emp,empty⟩ := List.append_eq_nil_iff.mp both
      intro i hi mem
      rcases List.mem_cons.mp mem with h|h
      · subst i; exact new.tight emp
      · exact old.tight empty i hi h


theorem unique_root (con : Connected E) (single : Single vs b) (atom : Atom b)
    (h : cross vs b ≤ 0) :
    ∃ r ∈ b.ports, ∀ y, y ∉ b.ports → b.proj y = r := by
  let z := extras vs b
  let t := outside vs b
  have nn (i : V) (hi : i ∈ b.ports) : 0 ≤ z i := extras_nn con single hi
  have valid (i : V) (hi : i ∈ b.ports) : z i ≤ t := extras_le con single hi
  have nonneg : ∀ i ∈ b.ports, 0 ≤ z i * (t-z i) :=
    fun i hi => Rat.mul_nonneg (nn i hi) (by have := valid i hi;grind)
  obtain ⟨lb,eq⟩ := sum_ge _ _ nonneg
  have sum : total b.ports (fun i => z i*(t-z i)) = 2*cross vs b := cross_total vs b
  have zero := eq (by grind)
  have full (x : V) (hx : x ∉ b.ports) : z (b.proj x) = t := by
    have p : 1 ≤ z (b.proj x) := paid_outside single hx
    have q := zero _ (b.port x)
    have u : t ≤ z (b.proj x) := by
      apply Rat.le_of_mul_le_mul_left _ (show 0 < z (b.proj x) by grind)
      grind
    exact Rat.le_antisymm (valid _ (b.port x)) u
  by_cases ex : ∃ x, x ∉ b.ports
  · obtain ⟨x,hx⟩ := ex
    refine ⟨_,b.port x,?_⟩
    intro y hy
    apply Classical.byContradiction
    intro ne
    have sub : [b.proj y,b.proj x] ⊆ b.ports := by
      intro i hi
      simp at hi
      have := b.port y
      have := b.port x
      grind
    have q := sum_subset _ _ z (by simp [ne]) b.distinct sub nn
    have all : total b.ports z = t := sum_extras vs b
    rw [cons_total,cons_total,all,full x hx] at q
    have p : 1 ≤ z (b.proj y) := paid_outside single hy
    change z (b.proj y) + (t + 0) ≤ t at q
    grind
  · have nz : b.ports ≠ [] := by intro e; have := atom.1; simp [e] at this
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nz
    exact ⟨r,hr,fun y hy => False.elim (ex ⟨y,hy⟩)⟩

theorem merged (con : Connected E) (simple : Simple E) (par : Parameters E vs D)
    (single : Single vs b) (atom : Atom b) (sch : Schedule E vs P (outside vs b) γ) :
    ∃ bs ms, Merged con vs P b γ bs ms := by
  obtain ⟨bs,ms,g⟩ := gather_bridges con simple par single sch b.ports b.distinct (fun _ h => h)
  have bill := g.bill
  rw [sum_extras] at bill
  refine ⟨bs,ms,bill,?_,?_,g.cross_le,?_⟩
  · intro e he
    rw [cons_total,g.cover e he]
    unfold hidden
    rw [total_scalar b.ports (1-keeps b e) (mark (b.proj e.1)),
        mark_total _ b.distinct,ite_eq_left (b.port _)]
    grind
  · by_cases z : γ = 0
    · exact .inl z
    · right
      intro x hx y hy
      have h := g.gain z x hx y hy
      rw [ite_eq_left (b.port y)] at h
      exact h
  · intro empty
    have cross0 : cross vs b ≤ 0 := by
      have t := g.cross_le
      rw [empty] at t
      exact t
    obtain ⟨r,hr,unique⟩ := unique_root con single atom cross0
    obtain ⟨xs,path⟩ := g.tight empty r hr hr
    have mem := (fibre_info con simple single hr).2.2.2.2
    have char (x : V) : b.proj x = r ↔ x ∈ r::xs := (mem x).symm.trans (path.members x)
    refine ⟨r,xs,hr,(List.nodup_cons.mp path.nd).2,?_,?_,path.steps,?_⟩
    · intro x hx p
      have eq := (char x).mpr (List.mem_cons_of_mem _ hx)
      rw [b.fixes _ p] at eq
      exact (List.nodup_cons.mp path.nd).1 (eq ▸ hx)
    · intro x
      by_cases p : x ∈ b.ports
      · exact .inl p
      have h := (char x).mp (unique x p)
      exact .inr ((List.mem_cons.mp h).resolve_left (fun e => p (e.symm ▸ hr)))
    · intro x y adj
      by_cases inb : x ∈ b.ports ∧ y ∈ b.ports
      · exact .inl inb
      have eq : b.proj x = b.proj y := by
        have h : b.proj x = b.proj y ∨ (b.proj x = x ∧ b.proj y = y) := by
          rcases adj with a|a
          · exact b.retract _ a
          · have h := b.retract _ a; simp only at h; grind
        have := b.port x
        have := b.port y
        grind
      have px : b.proj x = r := by
        by_cases p : x ∈ b.ports
        · rw [eq]; exact unique _ (by grind)
        · exact unique _ p
      exact .inr (path.only _ ((mem x).mpr px) _ ((mem y).mpr (eq.symm.trans px)) adj)

#print axioms Lollipop.Assembly.Forest.merged
end Lollipop.Assembly.Forest
