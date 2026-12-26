/-
  Recursion on the number of ports. The input to the final theorem is
  a graph and estimates on its irreducible projections. Neither the
  rooted block tree, the covering identity nor any sizes are inputs.
-/
import AssemblySplit
namespace Lollipop.Assembly
open Network Local Blocks
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V} {D : Law}

def Prepared (D : Law) (vs : List V) (b : Piece E) : Prop :=
  ∃ bs : List (Piece E), ∃ a : Entry, Tree D vs bs a ∧ a.size = width b ∧
    ∀ e ∈ E, total bs (fun p => keeps p e) = keeps b e

def LocalBounds (E : List (Edge V)) : Prop :=
  ∀ b : Piece E, Atom b → 2 ≤ width b →
    ∃ u : Estimate b, u.δ = delta b ∧ 0 < rank b ∧ rank b ≤ choose (width b) ∧ 3*u.M ≤ width b

def Simple (E : List (Edge V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧ ∀ i j : V, i ≠ j →
    total E (fun e => mark e.1 i * mark e.2 j + mark e.2 i * mark e.1 j) ≤ 1

theorem projected_simple (simple : Simple E) (b : Piece E) {i j : V} (ne : i ≠ j) :
    total E (link b i j) ≤ 1 := by
  apply Rat.le_trans _ (simple.2 i j ne)
  apply sum_le_on
  intro e he
  unfold link pin mark
  rcases b.retract e he with h|⟨u,v⟩
  · rw [h]
    split <;> split <;> grind (splits := 14)
  · rw [u,v]; exact Rat.le_refl

theorem bridge_one (con : Connected E) (simple : Simple E) (b : Piece E)
    {i j : V} (ports : b.ports = [i,j]) : total E (link b i j) = 1 := by
  have ne : i ≠ j := by have d := b.distinct; simp [ports] at d; exact d
  have cap := projected_simple simple b ne
  have at_i : b.proj i = i := b.fixes _ (by simp [ports])
  have at_j : b.proj j = j := b.fixes _ (by simp [ports])
  have p (x : V) : b.proj x = i ∨ b.proj x = j := by simpa [ports] using b.port x
  have pos : ∃ e ∈ E, link b i j e = 1 := by
    apply Classical.byContradiction
    intro no
    have along : ∀ e ∈ E, pin b i e.1 = pin b i e.2 := by
      intro e he
      have neq : link b i j e ≠ 1 := fun h => no ⟨e,he,h⟩
      have := p e.1
      have := p e.2
      unfold link pin mark at neq
      unfold pin mark
      grind
    obtain ⟨q,h,sub⟩ := con i j
    have eq := walk_equal h (pin b i) (fun e he => along e (sub e he))
    unfold pin mark at eq
    grind
  have nn (xs : List (Edge V)) : 0 ≤ total xs (link b i j) := by
    apply (sum_ge _ _ _).1
    intro e _
    unfold link pin mark
    split <;> split <;> split <;> split <;> grind
  obtain ⟨e,he,val⟩ := pos
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp he
  have helper (xs : List (Edge V)) (hx : xs = l++e::r) : 1 ≤ total xs (link b i j) := by
    rw [hx,sum_append',cons_total,val]
    have := nn l
    have := nn r
    grind
  exact Rat.le_antisymm cap (helper E eq)

omit [DecidableEq V] in
theorem pack_size (xs : List Entry) : (pack xs).size = total xs Entry.size := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack,cons_total]
    simp only [join,ih]

theorem gather (con : Connected E) {d b : Piece E} (s : Sub d b)
    (is : List V) (sub : is ⊆ d.ports)
    (each : ∀ i, ∀ hi : i ∈ d.ports, Prepared D vs (branch con s i hi)) :
    ∃ cs : List (Child E), (∀ c ∈ cs, Tree D vs c.1 c.2) ∧
      is.map (fun i => mass b.ports d i-1) = (entries cs).map Entry.size ∧
      ∀ e ∈ E, total (forest cs) (fun p => keeps p e) =
        total is (fun i => mark (d.proj e.1) i * (keeps b e - keeps d e)) := by
  induction is with
  | nil => exact ⟨[],by simp, rfl,fun _ _ => rfl⟩
  | cons i is ih =>
    have hi := sub List.mem_cons_self
    obtain ⟨bs,a,t,eq,h⟩ := each i hi
    obtain ⟨cs,trs,sz,cov⟩ := ih (fun _ hy => sub (List.mem_cons_of_mem _ hy))
    refine ⟨(bs,a)::cs,?_,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact t
      · exact trs c hc
    · rw [branch_width] at eq
      change _ = a.size :: (entries cs).map Entry.size
      rw [List.map_cons,eq,sz]
    · intro e he
      change total (bs ++ forest cs) _ = _
      rw [sum_append',h e he,cov e he,cons_total,branch_edge con s hi he]

omit [DecidableEq V] in
theorem width_nonneg {b : Piece E} {r : V} (h : r ∈ b.ports) : 0 ≤ width b := by
  have := Rat.natCast_le_natCast.mpr (show 1 ≤ b.ports.length from List.length_pos_of_mem h)
  unfold width
  grind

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

def whole (E : List (Edge V)) (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs) :
    Piece E where
  proj := id
  ports := vs
  distinct := nd
  port := all
  fixes _ _ := rfl
  retract _ _ := .inr ⟨rfl,rfl⟩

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

#print axioms Lollipop.Assembly.decomposition
#print axioms Lollipop.Assembly.graph_bound
end Lollipop.Assembly
