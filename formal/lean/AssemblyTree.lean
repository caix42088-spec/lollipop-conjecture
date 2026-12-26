/-
  From a rooted decomposition of the edge list to (8) and (9).
  Branch sizes are checked against fibres of actual graph projections.
  The cycle rank and the representative's membership are recovered
  from the kept edges. The tree does not take hitting times as inputs.
-/
import Blocks
import AssemblyShore
namespace Lollipop.Assembly
open Network Local Blocks
set_option maxHeartbeats 2400000
variable {V : Type} [DecidableEq V] {E : List (Edge V)}

def Sub (d b : Piece E) := d.ports ⊆ b.ports
def Atom (b : Piece E) := 2 ≤ b.ports.length ∧
  ∀ d : Piece E, Sub d b → 2 ≤ d.ports.length → b.ports.length ≤ d.ports.length

def edgeCount (b : Piece E) := total E (keeps b)
def width (b : Piece E) := (b.ports.length:Rat)-1
def rank (b : Piece E) := edgeCount b - width b
def delta (b : Piece E) := max 2 (width b - (choose (width b) - rank b))
def value (D : Law) (b : Piece E) (u : Estimate b) :=
  base D.q (width b) (D.N-width b) u.K u.D u.δ

structure Parameters (E : List (Edge V)) (vs : List V) (D : Law) : Prop where
  nd : vs.Nodup
  all : ∀ x, x ∈ vs
  vertices : (vs.length:Rat) = D.N+1
  edges : D.q = 2*(E.length:Rat)
  bridge : ∀ x, IsCount x → 0 ≤ x → x+1 ≤ D.N →
    D.P (x+1)-D.P x = (x+1)*(D.N-x)*(D.q+1-2*min (x+1) (D.N-x))

variable {vs : List V} {D : Law}

theorem all_edges {bs : List (Piece E)} (cov : Covers bs) :
    total bs edgeCount = (E.length:Rat) := by
  unfold edgeCount
  rw [sum_swap bs E keeps]
  have eq : total E (fun e => total bs (fun b => keeps b e)) = total E (fun _ => 1) :=
    sum_congr _ cov
  rw [eq,sum_constant]
  grind

theorem all_mass (vs : List V) (b : Piece E) :
    total b.ports (mass vs b) = (vs.length:Rat) := by
  have e := group_sum vs b (fun _ => 1)
  rw [sum_constant] at e
  have h : total b.ports (fun i => mass vs b i * 1) = total b.ports (mass vs b) := by
    apply sum_congr
    intro i _
    grind
  rw [h] at e
  grind

theorem two_ports (b : Piece E) {i j : V} (ports : b.ports = [i,j]) :
    edgeCount b = total E (link b i j) ∧ volume b i + volume b j = 2*(E.length:Rat) := by
  have ne : i ≠ j := by have d := b.distinct; simp [ports] at d; exact d
  have p (x : V) : b.proj x = i ∨ b.proj x = j := by
    have h := b.port x
    simpa [ports] using h
  constructor
  · apply sum_congr
    intro e _
    have := p e.1
    have := p e.2
    unfold keeps link pin mark
    grind
  · unfold volume
    rw [← total_add]
    have eq : total E (fun e => weight (pin b i) e + weight (pin b j) e) =
        total E (fun _ => 2) := by
      apply sum_congr
      intro e _
      have := p e.1
      have := p e.2
      unfold weight pin mark
      grind
    rw [eq,sum_constant]
    grind

/-- The projection keeps exactly the single edge across this cut. -/
structure Bridge (vs : List V) (b : Piece E) (x : Rat) (i j : V) : Prop where
  ports : b.ports = [i,j]
  one : total E (link b i j) = 1
  down : mass vs b i = x+1 ∨ mass vs b j = x+1

theorem bridge_bound {H : V → V → Rat} (hit : Solves E H)
    (con : Connected E) (par : Parameters E vs D) {b : Piece E} {i j : V} {x : Rat}
    (cut : Bridge vs b x i j) (nc : IsCount x) (nn : 0 ≤ x) (fit : x+1 ≤ D.N) :
    routed H vs b ≤ D.P (x+1)-D.P x := by
  have n := all_mass vs b
  rw [cut.ports,cons_total,cons_total,par.vertices] at n
  change mass vs b i + (mass vs b j + 0) = _ at n
  have sum := (two_ports b cut.ports).2
  rw [← par.edges] at sum
  have a := cut.down
  have c : mass vs b i * mass vs b j = (x+1)*(D.N-x) := by rcases a with h|h <;> grind
  have ne : i ≠ j := by have d := b.distinct; simp [cut.ports] at d; exact d
  have rev : total E (link b j i) = 1 := by
    rw [← cut.one]
    apply sum_congr
    intro e _
    unfold link
    grind
  have l := shore con par.nd par.all b (by simp [cut.ports]) ne cut.one
  have r := shore con par.nd par.all b (by simp [cut.ports]) ne.symm rev
  have h : max (volume b i) (volume b j) ≤ D.q+1-2*min (x+1) (D.N-x) := by
    rw [Rat.max_def,Rat.min_def]
    split <;> split <;> grind
  rw [bridge_pair H hit b cut.ports cut.one vs,c,par.bridge x nc nn fit]
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (by grind) (by grind))

omit [DecidableEq V] in
theorem weights {xs : List Entry} {is : List V} (z : V → Rat)
    (same : is.map z = xs.map Entry.size) (ok : ∀ a ∈ xs, 0 ≤ a.size) :
    total is z = (pack xs).size ∧ Local.pairs (fun i j => z i*z j) is = Blocks.pairs xs ∧
    ∀ i ∈ is, 0 ≤ z i := by
  induction is generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,rfl,by simp⟩
    | cons => simp at same
  | cons i is ih =>
    cases xs with
    | nil => simp at same
    | cons a xs =>
      simp only [List.map_cons,List.cons.injEq] at same
      obtain ⟨e,c,n⟩ := ih same.2 (fun b hb => ok b (by simp [hb]))
      rw [cons_total,Local.pairs,total_scalar is (z i) z,e,c,same.1]
      refine ⟨rfl,rfl,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [same.1]; exact ok _ List.mem_cons_self
      · exact n j hj

/-- The parent fibre is determined by subtraction from the total mass. -/
theorem nonbridge_bound {H : V → V → Rat} (hit : Solves E H)
    (par : Parameters E vs D) {b : Piece E} (u : Estimate b) {root : V} {is : List V}
    (ports : b.ports = root::is) {xs : List Entry}
    (same : is.map (fun i => mass vs b i-1) = xs.map Entry.size)
    (ok : ∀ a ∈ xs, 0 ≤ a.size) (fit : width b + (pack xs).size ≤ D.N) :
    routed H vs b ≤ value D b u + D.q*u.M*
      ((D.N-width b-(pack xs).size)*(pack xs).size + Blocks.pairs xs) := by
  let z := fun i => mass vs b i-1
  obtain ⟨sz,c,n⟩ := weights z same ok
  have size : (b.ports.length:Rat) = width b + 1 := by unfold width; grind
  have extra : total b.ports z = D.N-width b := by
    unfold z
    rw [sum_sub b.ports (mass vs b) (fun _ => 1),all_mass,par.vertices,sum_constant,size]
    grind
  have up : z root = D.N-width b-(pack xs).size := by
    rw [ports,cons_total,sz] at extra
    grind
  have nn : ∀ i ∈ b.ports, 0 ≤ z i := by
    rw [ports]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · grind
    · exact n i hi
  have bound := routed_bound H u hit vs z (by intro i _; unfold z; grind) nn _ _ size extra
  rw [← par.edges,ports,Local.pairs,total_scalar is (z root) z,up,sz,c] at bound
  exact bound


abbrev Child (E : List (Edge V)) := List (Piece E) × Entry
def forest (cs : List (Child E)) := cs.flatMap Prod.fst
def entries (cs : List (Child E)) := cs.map Prod.snd

/-- A rooted assembly certificate. Only the edge partition, fibre sizes,
    graph parameters and local electrical estimates are needed. -/
inductive Tree (D : Law) (vs : List V) : List (Piece E) → Entry → Prop where
  | leaf : Tree D vs [] zero
  | fork {bs cs : List (Piece E)} {a c : Entry} (left : Tree D vs bs a)
      (right : Tree D vs cs c) (fit : a.size+c.size ≤ D.N) :
      Tree D vs (bs++cs) (join a c)
  | bridge {bs : List (Piece E)} {a : Entry} {i j : V} {b : Piece E}
      (child : Tree D vs bs a) (cut : Bridge vs b a.size i j) (fit : a.size+1 ≤ D.N) :
      Tree D vs (b::bs) (extend a (D.P (a.size+1)-D.P a.size))
  | block {cs : List (Child E)} {b : Piece E} {root : V} {is : List V}
      (children : ∀ c ∈ cs, Tree D vs c.1 c.2)
      (ports : b.ports = root::is)
      (same : is.map (fun i => mass vs b i-1) = (entries cs).map Entry.size)
      (u : Estimate b) (atom : Atom b) (deduct : u.δ = delta b) (large : 2 ≤ width b)
      (positive : 0 < rank b) (sparse : rank b ≤ choose (width b))
      (diam : 3*u.M ≤ width b)
      (fit : width b+(pack (entries cs)).size ≤ D.N) :
      Tree D vs (b::forest cs)
        (nonbridge D (entries cs) (width b) u.M (value D b u) (rank b) positive)

def Found (D : Law) (bs : List (Piece E)) (a : Entry) (c : Charge) : Prop :=
  ∃ b ∈ bs, ∃ u : Estimate b, Atom b ∧ u.δ = delta b ∧ 3*u.M ≤ width b ∧ 2 ≤ width b ∧ width b ≤ a.size ∧
    c.rank = rank b ∧ rank b ≤ choose (width b) ∧ c.gap = D.P (width b) - value D b u ∧
    rankSum a.log - c.rank ≤ choose (a.size-width b)

structure Checked (D : Law) (vs : List V) (H : V → V → Rat)
    (bs : List (Piece E)) (a : Entry) : Prop where
  built : Built D a
  cost : total bs (routed H vs) ≤ a.cost
  edges : total bs edgeCount = a.size + rankSum a.log
  cap : rankSum a.log ≤ choose a.size
  found : ∀ c ∈ a.log, Found D bs a c

omit [DecidableEq V] in
theorem append_rank (a c : List Charge) : rankSum (a++c) = rankSum a + rankSum c := by
  induction a with
  | nil => simp [rankSum] <;> grind
  | cons x xs ih => rw [List.cons_append,rankSum,rankSum,ih]; grind

omit [DecidableEq V] in
theorem combine {a b x y : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ choose a) (hy : y ≤ choose b) : x+y ≤ choose (a+b) := by
  have := Rat.mul_nonneg ha hb
  unfold choose at *
  grind

variable {H : V → V → Rat}

theorem checked_leaf : Checked (E := E) D vs H [] zero := by
  refine ⟨.leaf,?_,?_,?_,?_⟩ <;> simp [zero,total,rankSum,choose] <;> grind

theorem checked_join {bs cs : List (Piece E)} {a d : Entry}
    (left : Checked D vs H bs a) (right : Checked D vs H cs d)
    (fit : a.size+d.size ≤ D.N) : Checked D vs H (bs++cs) (join a d) := by
  have ha := (telescope left.built).2.1
  have hd := (telescope right.built).2.1
  refine ⟨.fork left.built right.built fit,?_,?_,?_,?_⟩
  · rw [sum_append']; exact add_le' left.cost right.cost
  · rw [sum_append',left.edges,right.edges]
    simp only [join,append_rank]
    grind
  · simp only [join,append_rank]
    exact combine ha hd left.cap right.cap
  · intro c hc
    simp only [join,List.mem_append] at hc
    rcases hc with h|h
    · obtain ⟨b,hb,u,atb,ded,dm,big,le,r,s,g,f⟩ := left.found c h
      refine ⟨b,List.mem_append_left _ hb,u,atb,ded,dm,big,?_,r,s,g,?_⟩
      · unfold join; grind
      · have := combine (show 0 ≤ a.size-width b by grind) hd f right.cap
        simp only [join,append_rank]
        rw [show a.size+d.size-width b = a.size-width b+d.size by grind]
        grind
    · obtain ⟨b,hb,u,atb,ded,dm,big,le,r,s,g,f⟩ := right.found c h
      refine ⟨b,List.mem_append_right _ hb,u,atb,ded,dm,big,?_,r,s,g,?_⟩
      · unfold join; grind
      · have := combine ha (show 0 ≤ d.size-width b by grind) left.cap f
        simp only [join,append_rank]
        rw [show a.size+d.size-width b = a.size+(d.size-width b) by grind]
        grind
where
  add_le' {a b c d : Rat} (ab : a ≤ b) (cd : c ≤ d) : a+c ≤ b+d := by grind

theorem children_built {cs : List (Child E)}
    (ok : ∀ c ∈ cs, Checked D vs H c.1 c.2) : ∀ a ∈ entries cs, Built D a := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact (ok c hc).built

theorem checked_pack (cs : List (Child E)) (ok : ∀ c ∈ cs, Checked D vs H c.1 c.2)
    (fit : (pack (entries cs)).size ≤ D.N) :
    Checked D vs H (forest cs) (pack (entries cs)) := by
  induction cs with
  | nil => exact checked_leaf
  | cons c cs ih =>
    have l := ok c List.mem_cons_self
    have nn := (telescope l.built).2.1
    change c.2.size + (pack (entries cs)).size ≤ D.N at fit
    have r := ih (fun a ha => ok a (by simp [ha])) (by grind)
    exact checked_join l r fit


theorem assemble (hit : Solves E H) (con : Connected E) (par : Parameters E vs D)
    {bs : List (Piece E)} {a : Entry} (tree : Tree D vs bs a) : Checked D vs H bs a := by
  induction tree with
  | leaf => exact checked_leaf
  | fork _ _ fit l r => exact checked_join l r fit
  | @bridge bs a i j b _ cut fit child =>
    obtain ⟨cnt,nn,_⟩ := telescope child.built
    have count := (two_ports b cut.ports).1.trans cut.one
    refine ⟨.bridge child.built fit Rat.le_refl,?_,?_,?_,?_⟩
    · rw [cons_total]
      have := bridge_bound hit con par cut cnt nn fit
      have := child.cost
      simp only [extend]
      grind
    · rw [cons_total,count,child.edges]
      simp only [extend]
      grind
    · have := child.cap
      simp only [extend,choose] at *
      grind
    · intro c hc
      obtain ⟨d,hd,u,atb,ded,dm,big,le,r,s,g,f⟩ := child.found c hc
      refine ⟨d,List.mem_cons_of_mem _ hd,u,atb,ded,dm,big,?_,r,s,g,?_⟩
      · unfold extend; grind
      · simp only [extend,choose] at *
        grind
  | @block cs b root is children ports same u atom deduct large positive sparse diam fit ih =>
    have ch := children_built ih
    have nn := fun a (ha : a ∈ entries cs) => (telescope (ch a ha)).2.1
    have count : IsCount (width b) := by
      refine ⟨is.length,?_⟩
      rw [width,ports,List.length_cons]
      grind
    have packFit : (pack (entries cs)).size ≤ D.N := by grind
    have chk := checked_pack cs ih packFit
    have z := (telescope chk.built).2.1
    have wh : 0 ≤ width b := by grind
    refine ⟨.block ch count positive u.nonneg diam fit,?_,?_,?_,?_⟩
    · have := nonbridge_bound hit par u ports same nn fit
      have := chk.cost
      rw [cons_total]
      simp only [nonbridge]
      grind
    · rw [cons_total,chk.edges]
      simp only [nonbridge,rankSum,rank]
      grind
    · simp only [nonbridge,rankSum]
      exact combine wh z sparse chk.cap
    · intro c hc
      simp only [nonbridge,List.mem_cons] at hc
      rcases hc with rfl|h
      · refine ⟨b,List.mem_cons_self,u,atom,deduct,diam,large,?_,rfl,sparse,rfl,?_⟩
        · simp only [nonbridge]; grind
        · have := chk.cap
          simp only [nonbridge,rankSum,choose] at *
          grind
      · obtain ⟨d,hd,v,atb,ded,dm,big,le,r,s,g,f⟩ := chk.found c h
        refine ⟨d,List.mem_cons_of_mem _ hd,v,atb,ded,dm,big,?_,r,s,g,?_⟩
        · simp only [nonbridge]; grind
        · have := combine wh (show 0 ≤ (pack (entries cs)).size-width d by grind) sparse f
          simp only [nonbridge,rankSum]
          rw [show width b+(pack (entries cs)).size-width d =
              width b+((pack (entries cs)).size-width d) by grind]
          grind

/-- Equation (8) and the rank identity. -/
theorem block_loss (hit : Solves E H) (con : Connected E) (par : Parameters E vs D)
    {bs : List (Piece E)} {a : Entry} (tree : Tree D vs bs a)
    (cov : Covers bs) (full : a.size = D.N) :
    Local.pairs (W H) vs + debt a.log ≤ D.P D.N ∧
    rankSum a.log = (E.length:Rat)-D.N := by
  have chk := assemble hit con par tree
  have h := (telescope chk.built).2.2.2
  have e := chk.edges
  rw [full] at h
  rw [all_edges cov,full] at e
  have := Rat.le_trans (global_bound H hit con cov vs) chk.cost
  grind

/-- Equation (9), retaining both the graph block witness and the total
    charge inequality. The bound on u follows from the other blocks. -/
theorem representative (hit : Solves E H) (con : Connected E) (par : Parameters E vs D)
    {bs : List (Piece E)} {a : Entry} (tree : Tree D vs bs a)
    (cov : Covers bs) (full : a.size = D.N) (cyclic : D.N < (E.length:Rat)) :
    let L := (E.length:Rat)-D.N
    let HT := Local.pairs (W H) vs
    HT + debt a.log ≤ D.P D.N ∧
    ∃ b ∈ bs, ∃ u : Estimate b, Atom b ∧ u.δ = delta b ∧ 3*u.M ≤ width b ∧ 2 ≤ width b ∧ width b ≤ D.N ∧
      0 < rank b ∧ rank b ≤ choose (width b) ∧ rank b ≤ L ∧ L-rank b ≤ choose (D.N-width b) ∧
      rank b*HT ≤ rank b*D.P D.N-L*(D.P (width b)-value D b u) := by
  obtain ⟨h,e⟩ := block_loss hit con par tree cov full
  have chk := assemble hit con par tree
  have upper := Rat.le_trans (global_bound H hit con cov vs) chk.cost
  obtain ⟨c,hc,bound⟩ := one_block chk.built full upper (by grind)
  obtain ⟨b,hb,u,atb,ded,dm,big,le,r,s,g,f⟩ := chk.found c hc
  have mem : ∀ cs : List Charge, c ∈ cs → c.rank ≤ rankSum cs := by
    intro cs
    induction cs with
    | nil => simp
    | cons d cs ih =>
      intro hc'
      rw [rankSum]
      rcases List.mem_cons.mp hc' with rfl|h'
      · have := rank_nonneg cs; grind
      · have := d.positive; have := ih h'; grind
  have := mem a.log hc
  have := c.positive
  refine ⟨h,b,hb,u,atb,ded,dm,big,?_,?_,s,?_,?_,?_⟩ <;> grind

#print axioms Lollipop.Assembly.assemble
#print axioms Lollipop.Assembly.block_loss
#print axioms Lollipop.Assembly.representative
end Lollipop.Assembly
