/-
  A one-sided bridge budget for n=9,10. Keep all existing Tree, Checked,
  and Built definitions. Only the bound on each bridge increment is
  weakened. All local estimates and the chosen representative still refer
  to the original graph. The copied induction steps are isolated here
  so the exact-increment interface of AssemblyTree remains available.
-/
import SmallSparse
namespace Lollipop.Assembly.Perturb
open Network Local Blocks
set_option maxHeartbeats 3300000
variable {V : Type} [DecidableEq V] {E : List (Edge V)}
structure Parameters (E : List (Edge V)) (vs : List V) (D : Law) : Prop where
  nd : vs.Nodup
  all : ∀ x, x ∈ vs
  vertices : (vs.length:Rat) = D.N+1
  edges : D.q = 2*(E.length:Rat)
  bridge : ∀ x, IsCount x → 0 ≤ x → x+1 ≤ D.N →
    D.P (x+1)-D.P x ≥ (x+1)*(D.N-x)*(D.q+1-2*min (x+1) (D.N-x))

variable {vs : List V} {D : Law}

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
  rw [bridge_pair H hit b cut.ports cut.one vs,c]
  apply Rat.le_trans _ (par.bridge x nc nn fit)
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (by grind) (by grind))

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

variable {H : V → V → Rat}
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
omit [DecidableEq V] in
theorem root_bound (par : Parameters E vs D) (b : Piece E) : width b ≤ D.N := by
  have h := b.distinct.length_le_of_subset (l₂ := vs) (fun x _ => par.all x)
  have := Rat.natCast_le_natCast.mpr h
  have := par.vertices
  unfold width
  grind

theorem join_atom (con : Connected E) (simple : Simple E) (est : LocalBounds E)
    (par : Parameters E vs D) {d b : Piece E} {r : V} {is : List V} (s : Sub d b)
    (rad : Radial b r) (order : d.ports = r::is) (atom : Atom d)
    (each : ∀ i, ∀ hi : i ∈ d.ports, Prepared D vs (branch con s i hi)) :
    Prepared D vs b := by
  have hr : r ∈ d.ports := by simp [order]
  obtain ⟨rs,a,tr,ar,er⟩ := each r hr
  obtain ⟨cs,trees,sizes,edges⟩ := gather con s is (by rw [order]; simp) each
  let z := fun i => mass b.ports d i - 1
  have rem : (pack (entries cs)).size = total is z := by
    rw [pack_size]
    unfold total
    rw [← sizes]
  have ar' := ar
  rw [branch_width] at ar'
  have balance : a.size+(width d+(pack (entries cs)).size) = width b := by
    have h : total d.ports z = (b.ports.length:Rat) - (d.ports.length:Rat) := by
      unfold z
      rw [sum_sub d.ports (mass b.ports d) (fun _ => 1),all_mass,sum_constant]
      grind
    have h' : total d.ports z = z r + total is z := by rw [order,cons_total]
    have eq : z r = a.size := ar'.symm
    rw [rem]
    unfold width
    grind
  have rootnn : 0 ≤ a.size := ar ▸ width_nonneg (branch_root con s hr)
  have full := root_bound par b
  have fit : width d+(pack (entries cs)).size ≤ D.N := by grind
  have same : is.map (fun i => mass vs d i-1) = (entries cs).map Entry.size := by
    rw [← sizes]
    apply List.map_congr_left
    intro i hi
    have p : i ∈ d.ports := by simp [order,hi]
    have ne : i ≠ r := by
      have nd := d.distinct
      rw [order] at nd
      have := (List.nodup_cons.mp nd).1
      grind
    rw [branch_mass con s rad hr par.nd par.all ne]
  have middle : ∃ t : Entry, Tree D vs (d::forest cs) t ∧
      t.size = width d+(pack (entries cs)).size := by
    by_cases large : 2 ≤ width d
    · obtain ⟨u,ded,p,k,v⟩ := est d atom large
      exact ⟨_,.block trees order same u atom ded large p k v fit,rfl⟩
    · have h := atom.1
      unfold width at large
      rw [order,List.length_cons] at large h
      cases is with
      | nil => simp at h
      | cons i is =>
        cases is with
        | cons => simp at large; grind
        | nil =>
          cases cs with
          | nil => simp [entries] at same
          | cons c cs =>
            cases cs with
            | cons => simp [entries] at same
            | nil =>
              have one := bridge_one con simple d order
              have sz : width d = 1 := by rw [width,order]; simp; grind
              have down : mass vs d i = c.2.size+1 := by simp [entries] at same; grind
              have packone : (pack (entries [c])).size = c.2.size := by
                simp [entries,pack,join,zero] <;> grind
              have cut : Bridge vs d c.2.size r i := by
                exact ⟨order,one,.inr down⟩
              have tc := trees c List.mem_cons_self
              have len : c.2.size+1 ≤ D.N := by grind
              have f : forest [c] = c.1 := by simp [forest]
              rw [f]
              refine ⟨_,.bridge tc cut len,?_⟩
              simp only [extend]
              grind
  obtain ⟨t,td,eq⟩ := middle
  refine ⟨rs++(d::forest cs),join a t,.fork tr td (by grind),?_,?_⟩
  · simp only [join]; grind
  · intro e he
    rw [sum_append',er e he,cons_total,edges e he,branch_edge con s hr he]
    have h := mark_sum d.ports d.distinct (d.proj e.1) (fun _ => keeps b e-keeps d e)
    rw [ite_eq_left (d.port e.1),order,cons_total] at h
    grind

theorem prepare (con : Connected E) (simple : Simple E) (est : LocalBounds E)
    (par : Parameters E vs D) (b : Piece E) (r : V) (rad : Radial b r) :
    Prepared D vs b := by
  by_cases big : 2 ≤ b.ports.length
  · obtain ⟨d,is,s,order,atom⟩ := ordered con rad.1 big
    have hr : r ∈ d.ports := by simp [order]
    apply join_atom con simple est par s rad order atom
    intro i hi
    exact prepare con simple est par (branch con s i hi) i (branch_radial con s hi rad hr)
  · have len : b.ports.length = 1 := by have := List.length_pos_of_mem rad.1; omega
    have const (x : V) : b.proj x = r := by
      apply Classical.byContradiction
      intro ne
      exact big (distinct_two (b.port x) rad.1 ne)
    refine ⟨[],zero,.leaf,?_,?_⟩
    · rw [width,len]
      simp [zero] <;> grind
    · intro e _
      simp [total,keeps,const]
termination_by b.ports.length
decreasing_by exact branch_smaller con s hi atom.1

theorem decomposition (con : Connected E) (simple : Simple E) (est : LocalBounds E)
    (par : Parameters E vs D) :
    ∃ bs : List (Piece E), ∃ a : Entry, Tree D vs bs a ∧ Covers bs ∧ a.size = D.N := by
  have n : vs ≠ [] := by
    intro h
    have := par.vertices
    have := D.order
    rw [h] at *
    simp at *
    grind
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil vs n
  let b := whole E vs par.nd par.all
  have rad : Radial b r := ⟨hr,fun _ => .inr rfl⟩
  obtain ⟨bs,a,t,sz,cov⟩ := prepare con simple est par b r rad
  refine ⟨bs,a,t,?_,?_⟩
  · intro e he
    rw [cov e he]
    simp [keeps,b,whole,simple.1 e he]
  · have eq : width b = (vs.length:Rat)-1 := rfl
    rw [sz,eq,par.vertices]
    grind

/-- No decomposition certificate occurs among the hypotheses. -/
theorem graph_bound {H : V → V → Rat} (hit : Solves E H)
    (con : Connected E) (simple : Simple E) (est : LocalBounds E)
    (par : Parameters E vs D) (cyclic : D.N < (E.length:Rat)) :
    let L := (E.length:Rat)-D.N
    let HT := Local.pairs (W H) vs
    ∃ bs : List (Piece E), ∃ a : Entry, Tree D vs bs a ∧ Covers bs ∧ a.size = D.N ∧
    HT + debt a.log ≤ D.P D.N ∧
    ∃ b ∈ bs, ∃ u : Estimate b, Atom b ∧ u.δ = delta b ∧ 3*u.M ≤ width b ∧ 2 ≤ width b ∧ width b ≤ D.N ∧
      0 < rank b ∧ rank b ≤ choose (width b) ∧ rank b ≤ L ∧ L-rank b ≤ choose (D.N-width b) ∧
      rank b*HT ≤ rank b*D.P D.N-L*(D.P (width b)-value D b u) := by
  obtain ⟨bs,a,tr,cov,sz⟩ := decomposition con simple est par
  exact ⟨bs,a,tr,cov,sz,representative hit con par tr cov sz cyclic⟩


open Graph Budget
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
variable {A : V → V → Bool} {N m h : Nat}

def exceptional (N m : Nat) : Prop :=
  (N=8 ∧ m=9) ∨ (N=9 ∧ m=10) ∨ (N=9 ∧ m=11)

def extra (N : Nat) (x : Rat) : Rat :=
  if x < 5 then 0 else if N=8 then 14 else if x < 6 then 16 else 39

def bill (N m j : Nat) : Rat := 2*(m:Rat)*S N j-T N j + extra N j

def cycleCap (N m : Nat) (h : Rat) : Rat :=
  base (2*m) h ((N:Rat)-h) (h*(h+1)*(h+2)/12) (h*(h+2)/6) 2

def mergeOK (N m : Nat) : Bool :=
  (List.range (N+1)).all fun a =>
    (List.range (N+1-a)).all fun b =>
      decide (2*(m:Rat)*a*b*((N:Rat)-a-b) ≤ 3*(bill N m (a+b)-bill N m a-bill N m b))

def scoreOK (N m : Nat) : Bool :=
  (List.range (N+1)).all fun h =>
    let t := bill N m N-(Short.target N).value
    let L := (m:Rat)-N
    decide (2 ≤ h → (0 ≤ t ∧ min L (choose h)*t < L*(bill N m h-cycleCap N m h)))

theorem checks (ex : exceptional N m) : mergeOK N m = true ∧ scoreOK N m = true := by
  rcases ex with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

noncomputable def law (ex : exceptional N m) : Law where
  q := 2*(m:Rat)
  N := N
  P := fun x => P N (2*m) x + extra N x
  order := Rat.natCast_nonneg
  edges := by have := Rat.natCast_nonneg (a:=m);grind
  empty := by
    have e := six N 0 (2*(m:Rat))
    simp [s6,T] at e
    rw [extra,ite_eq_left (by decide : (0:Rat)<5)]
    grind
  merge := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩ _ _ h
    have fit : a+b ≤ N := Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add];exact h)
    have v := List.all_eq_true.mp (checks ex).1 a (List.mem_range.mpr (by omega))
    have w := of_decide_eq_true (List.all_eq_true.mp v b (List.mem_range.mpr (by omega)))
    unfold bill at w
    rw [Rat.natCast_add] at w
    rw [← Rat.natCast_add,P_exact,P_exact,P_exact,Rat.natCast_add]
    grind

omit [DecidableEq V] in
theorem parameters (g : Census.Valid A vs) (len : vs.length=N+1)
    (ex : exceptional N (edges A vs).length) : Parameters (edges A vs) vs (law ex) := by
  refine ⟨g.nd,g.full,?_,rfl,?_⟩
  · change (vs.length:Rat)=(N:Rat)+1
    rw [len];grind
  · rintro _ ⟨j,rfl⟩ _ _
    have z := Budget.increment N j (2*((edges A vs).length:Rat))
    have t : extra N j ≤ extra N ((j:Rat)+1) := by
      unfold extra
      grind
    dsimp only [law]
    grind

#print axioms parameters


omit [DecidableEq V] in
private theorem estimate {K D δ h : Rat} (big : 2 ≤ h) (fit : h ≤ (N:Rat))
    (m : Nat) (p : 2 ≤ δ) (k : 12*K ≤ h*(h+1)*(h+2)) (d : 6*D ≤ h*(h+2)) :
    base (2*m) h ((N:Rat)-h) K D δ ≤ cycleCap N m h := by
  have w := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ (N:Rat)-h by grind)
  have z := Rat.mul_le_mul_of_nonneg_left (show K+((N:Rat)-h)*D ≤
      h*(h+1)*(h+2)/12+((N:Rat)-h)*(h*(h+2)/6) by grind)
      (Rat.natCast_nonneg (a:=m))
  have v := Rat.mul_nonneg (show 0 ≤ h+1 by grind) (show 0 ≤ h by grind)
  have r := Rat.mul_nonneg (show 0 ≤ (N:Rat)-h by grind) (show 0 ≤ h by grind)
  have x := Rat.mul_le_mul_of_nonneg_right p
    (show 0 ≤ choose (h+1)+((N:Rat)-h)*h by unfold choose; grind)
  unfold cycleCap base
  grind

private theorem cost_bound (g : Census.Valid A vs) {b : Piece (edges A vs)}
    (u : Estimate b) (atom : Atom b) (ded : u.δ = delta b) (big : 2 ≤ width b)
    (fit : width b ≤ (N:Rat)) :
    base (2*((edges A vs).length:Rat)) (width b) ((N:Rat)-width b) u.K u.D u.δ ≤
      cycleCap N (edges A vs).length (width b) := by
  obtain ⟨k,⟨i,hi,d⟩,_⟩ := canonical_sums g.con u
  rw [k,d,ded]
  exact estimate big fit _ (by rw [delta,Rat.max_def];split <;> grind)
    (kirchhoff_cycle g.con atom big) (row_cycle g.con atom big hi)

private theorem bill_eq (ex : exceptional N m) (h : Nat) : (law ex).P h = bill N m h := by
  dsimp only [law,bill]
  rw [P_exact]

theorem exclude (g : Census.Valid A vs) (len : vs.length=N+1)
    (ex : exceptional N (edges A vs).length) :
    Census.HT g < Rank.Near.threshold (N+1) := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  have par := parameters g len ex
  have cy : (N:Rat) < ((edges A vs).length:Rat) :=
    Rat.natCast_lt_natCast.mpr (by unfold exceptional at ex; omega)
  have simple := simple_edges g
  obtain ⟨_,_,_,_,_,_,b,_,u,atom,ded,_,big,fit,pos,cap,lo,_,rep⟩ :=
    graph_bound hit g.con simple (automatic g.con simple) par cy
  change width b ≤ (N:Rat) at fit
  change rank b ≤ ((edges A vs).length:Rat)-N at lo
  have val : value (law ex) b u ≤ cycleCap N (edges A vs).length (width b) :=
    cost_bound g u atom ded big fit
  have rb : rank b ≤ min (((edges A vs).length:Rat)-N) (choose (width b)) := by
    rw [Rat.min_def]; split <;> grind
  rw [width_count atom] at fit val big rb rep
  have small : hNat b ≤ N := Rat.natCast_le_natCast.mp fit
  have large : 2 ≤ hNat b := Rat.natCast_le_natCast.mp big
  have e := of_decide_eq_true (List.all_eq_true.mp (checks ex).2 (hNat b) (List.mem_range.mpr (by omega)))
  obtain ⟨nn,lt⟩ := e large
  have x := Rat.mul_le_mul_of_nonneg_right rb nn
  have y := Rat.mul_le_mul_of_nonneg_left val (show 0 ≤ ((edges A vs).length:Rat)-N by grind)
  change rank b*Census.HT g ≤ rank b*(law ex).P N -
    (((edges A vs).length:Rat)-N)*((law ex).P (hNat b)-value (law ex) b u) at rep
  rw [bill_eq,bill_eq] at rep
  rw [Short.target_eq _ (by unfold exceptional at ex; omega)]
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pos)
  grind

#print axioms exclude
end Lollipop.Assembly.Perturb
