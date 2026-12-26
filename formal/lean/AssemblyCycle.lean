/-
  A cycle through any two ports, directly from the Boolean cut property.
  Start with a cycle through u. A new neighbour y of a cycle port z
  has a path back to the cycle avoiding z. Replace the arc that does
  not contain u. This makes the set of reachable cycle vertices closed.
-/
import AssemblyFoster
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 2200000
variable {V : Type} {E : List (Edge V)} {b : Piece E}

def Adj (E : List (Edge V)) (i j : V) := (i,j) ∈ E ∨ (j,i) ∈ E

theorem Adj.flip {i j : V} (h : Adj E i j) : Adj E j i := Or.symm h

inductive Arc (E : List (Edge V)) : V → List V → V → Prop where
  | last {x y : V} (h : Adj E x y) : Arc E x [] y
  | step {x i y : V} {xs : List V} (h : Adj E x i) (q : Arc E i xs y) :
      Arc E x (i::xs) y

variable {x y z : V} {xs ys : List V}

theorem Arc.join (l : Arc E x xs y) (r : Arc E y ys z) : Arc E x (xs++y::ys) z := by
  induction l with
  | last h => exact .step h r
  | step h _ ih => exact .step h (ih r)

theorem Arc.reverse (a : Arc E x xs y) : Arc E y xs.reverse x := by
  induction a with
  | last h => exact .last h.flip
  | step h _ ih => rw [List.reverse_cons]; exact ih.join (.last h.flip)

theorem Arc.split (a : Arc E x (xs++z::ys) y) : Arc E x xs z ∧ Arc E z ys y := by
  induction xs generalizing x with
  | nil =>
    cases a with
    | step h q => exact ⟨.last h,q⟩
  | cons i xs ih =>
    cases a with
    | step h q =>
      obtain ⟨l,r⟩ := ih q
      exact ⟨.step h l,r⟩

def RingAt (b : Piece E) (x : V) (xs : List V) :=
  Arc E x xs x ∧ (x::xs).Nodup ∧ (x::xs) ⊆ b.ports ∧ 2 ≤ xs.length

def Together (b : Piece E) (x y : V) := ∃ xs, RingAt b x xs ∧ y ∈ x::xs

theorem rotate (h : RingAt b x xs) (hz : z ∈ x::xs) :
    ∃ ys, RingAt b z ys ∧ (z::ys).Perm (x::xs) := by
  rcases List.mem_cons.mp hz with rfl|h'
  · exact ⟨_,h,List.Perm.refl _⟩
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h'
  obtain ⟨a,c⟩ := h.1.split
  have p : (z::(r++x::l)).Perm (x::(l++z::r)) :=
    List.perm_append_comm (l₁ := z::r) (l₂ := x::l)
  refine ⟨_,⟨c.join a,p.nodup_iff.mpr h.2.1,?_,?_⟩,p⟩
  · exact fun _ hy => h.2.2.1 (p.subset hy)
  · have := h.2.2.2
    simp at *
    omega

theorem together_ring (h : RingAt b z xs) (hx : x ∈ z::xs) (hy : y ∈ z::xs) :
    Together b x y := by
  obtain ⟨ys,r,p⟩ := rotate h hx
  exact ⟨ys,r,p.mem_iff.mpr hy⟩

/-- A path to the old cycle whose initial and internal vertices
    are new. Its last port is different from the forbidden z. -/
def Returns (b : Piece E) (old : List V) (z y : V) : Prop :=
  ∃ w ∈ old, w ≠ z ∧ ∃ mid, Arc E y mid w ∧ (y::mid).Nodup ∧
    (y::mid) ⊆ b.ports ∧ ∀ a ∈ y::mid, a ∉ old

theorem extend_return {old : List V} (h : Returns b old z y)
    (hx : x ∈ b.ports) (fresh : x ∉ old) (edge : Adj E x y) : Returns b old z x := by
  obtain ⟨w,hw,ne,mid,a,d,sub,off⟩ := h
  refine ⟨w,hw,ne,?_⟩
  by_cases k : x ∈ y::mid
  · rcases List.mem_cons.mp k with rfl|k
    · exact ⟨_,a,d,sub,off⟩
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp k
    have t : x::r ⊆ y::(l++x::r) := by intro i hi; simp; grind
    have nd : (x::r).Nodup := (List.nodup_append.mp (List.nodup_cons.mp d).2).2.1
    exact ⟨_,a.split.2,nd,fun _ hi => sub (t hi),fun _ hi => off _ (t hi)⟩
  · refine ⟨_,.step edge a,List.nodup_cons.mpr ⟨k,d⟩,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hx
      · exact sub hi
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact fresh
      · exact off i hi

theorem return_path (bc : Biconnected b) {old : List V} (hz : z ∈ old)
    (sub : old ⊆ b.ports) (sz : 2 ≤ old.length) (nd : old.Nodup)
    (hy : y ∈ b.ports) (fresh : y ∉ old) : Returns b old z y := by
  classical
  obtain ⟨x,hx,nx⟩ := another nd sz z
  let good := fun a => a ∈ old ∨ Returns b old z a
  let cut := fun a => decide (good a)
  apply Classical.byContradiction
  intro no
  have step (i j : V) (pi : i ∈ b.ports) (pj : j ∈ b.ports) (ni : i ≠ z)
      (nj : j ≠ z) (e : Adj E i j) (g : good i) : good j := by
    by_cases k : j ∈ old
    · exact .inl k
    right
    rcases g with h|h
    · exact ⟨i,h,ni,[],.last e.flip,by simp,by simp [pj],by simp [k]⟩
    · exact extend_return h pj k e.flip
  have nz : y ≠ z := by grind
  obtain ⟨e,he,l,r,c⟩ := bc z (sub hz) cut
    ⟨x,sub hx,nx,by simp [cut,good,hx]⟩ ⟨y,hy,nz,by simp [cut,good,fresh,no]⟩
  have adj : Adj E (b.proj e.1) (b.proj e.2) := by
    obtain ⟨a,d⟩ := (b.retract e he).resolve_left (by grind)
    rw [a,d]
    exact .inl he
  have iff : good (b.proj e.1) ↔ good (b.proj e.2) :=
    ⟨step _ _ (b.port _) (b.port _) l r adj,step _ _ (b.port _) (b.port _) r l adj.flip⟩
  exact c (by simp only [cut,iff])

theorem add_ear (bc : Biconnected b) (old : RingAt b z xs)
    (hx : x ∈ z::xs) (hy : y ∈ b.ports) (fresh : y ∉ z::xs)
    (e : Adj E z y) : Together b x y := by
  have sz : 2 ≤ (z::xs).length := by have := old.2.2.2; simp; omega
  obtain ⟨w,hw,ne,mid,a,d,sub,off⟩ :=
    return_path bc List.mem_cons_self old.2.2.1 sz old.2.1 hy fresh
  have wmem := (List.mem_cons.mp hw).resolve_left ne
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp wmem
  obtain ⟨p,q⟩ := old.1.split
  have choose : ∃ tail, Arc E w tail z ∧ x ∈ z::w::tail ∧
      (w::tail++[z]).Nodup ∧ (w::tail++[z]) ⊆ z::(l++w::r) := by
    have nd := old.2.1
    simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons] at nd
    by_cases k : x ∈ l
    · refine ⟨l.reverse,p.reverse,by simp [k],?_,?_⟩
      · have rev := (List.reverse_perm l).nodup_iff.mpr nd.2.1
        simp only [List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_reverse,
          List.not_mem_nil,List.nodup_nil]
        grind
      · intro i hi
        simp only [List.mem_append,List.mem_cons,List.mem_reverse] at *
        grind
    · refine ⟨r,q,by grind,?_,?_⟩
      · simp only [List.nodup_append,List.nodup_cons,List.mem_cons,
          List.not_mem_nil,List.nodup_nil]
        grind
      · intro i hi
        simp only [List.mem_append,List.mem_cons] at *
        grind
  obtain ⟨tail,path,keep,nd,back⟩ := choose
  have ring : RingAt b z ((y::mid)++w::tail) := by
    refine ⟨(Arc.step e a).join path,?_,?_,by simp; omega⟩
    · have together : ((y::mid)++(w::tail++[z])).Nodup :=
        List.nodup_append.mpr ⟨d,nd,fun i hi j hj eq => off i hi (eq.symm ▸ back hj)⟩
      have swap := (List.perm_append_comm (l₁ := [z]) (l₂ := (y::mid)++w::tail)).nodup_iff
      rw [List.append_assoc] at swap
      exact swap.mpr together
    · intro i hi
      have prev := old.2.2.1
      rcases List.mem_cons.mp hi with h|h
      · exact prev (by simp [h])
      rcases List.mem_append.mp h with h|h
      · exact sub h
      · exact prev (back (List.mem_append_left _ h))
  exact together_ring ring (by grind) (by simp)


theorem next_port [DecidableEq V] (atom : Atom b) (large : 2 ≤ width b)
    (hx : x ∈ b.ports) (hz : z ∈ b.ports) (ne : x ≠ z) :
    ∃ y ∈ b.ports, y ≠ x ∧ y ≠ z ∧ Adj E x y := by
  obtain ⟨e,he,h,l,r⟩ := neighbor atom large hx hz ne
  unfold incidentAt pin mark at h
  have eq : b.proj e.1 ≠ b.proj e.2 := by intro k; rw [k] at h; grind
  obtain ⟨a,c⟩ := (b.retract e he).resolve_left eq
  by_cases k : b.proj e.1 = x
  · refine ⟨_,b.port e.2,by grind,r,.inl ?_⟩
    rw [← k,a,c]
    exact he
  · have f : b.proj e.2 = x := by grind
    refine ⟨_,b.port e.1,k,l,.inr ?_⟩
    rw [← f,a,c]
    exact he

theorem start_ring (atom : Atom b) (large : 2 ≤ width b)
    (hx : x ∈ b.ports) : ∃ xs, RingAt b x xs := by
  classical
  obtain ⟨w,hw,nw⟩ := another b.distinct atom.1 x
  obtain ⟨z,hz,nz,_,edge⟩ := next_port atom large hx hw nw.symm
  obtain ⟨y,hy,ny,nyz,first⟩ := next_port atom large hx hz nz.symm
  have sub : [x,z] ⊆ b.ports := by intro j hj; simp at hj; grind
  obtain ⟨t,ht,nt,mid,a,nd,incl,off⟩ :=
    return_path (no_cut atom) (show x ∈ [x,z] by simp) sub (by simp) (by simp [Ne.symm nz])
      hy (by simp [ny,nyz])
  have eq : t = z := by simp at ht; grind
  subst t
  refine ⟨_,(Arc.step first a).join (.last edge.flip),?_,?_,by simp⟩
  · have joined : ((y::mid)++[z,x]).Nodup :=
      List.nodup_append.mpr ⟨nd,by simp [nz],by
        intro i hi j hj
        have := off i hi
        simp at hj this
        grind⟩
    have swap := (List.perm_append_comm (l₁ := [x]) (l₂ := (y::mid)++[z])).nodup_iff
    rw [List.append_assoc] at swap
    exact swap.mpr joined
  · intro i hi
    rcases List.mem_cons.mp hi with h|h
    · exact h.symm ▸ hx
    rcases List.mem_append.mp h with h|h
    · exact incl h
    · simp at h; grind

theorem common_cycle (atom : Atom b) (large : 2 ≤ width b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) : Together b x y := by
  classical
  have bc := no_cut atom
  obtain ⟨xs,ring⟩ := start_ring atom large hx
  have extend (i j : V) (hj : j ∈ b.ports) (adj : Adj E i j) (h : Together b x i) :
      Together b x j := by
    obtain ⟨old,h,mem⟩ := h
    obtain ⟨ys,r,p⟩ := rotate h mem
    by_cases k : j ∈ i::ys
    · exact together_ring r (p.mem_iff.mpr List.mem_cons_self) k
    · exact add_ear bc r (p.mem_iff.mpr List.mem_cons_self) hj k adj
  by_cases eq : y = x
  · exact ⟨xs,ring,by simp [eq]⟩
  apply Classical.byContradiction
  intro no
  have sz : 2 ≤ (x::xs).length := by have := ring.2.2.2; simp; omega
  obtain ⟨z,hz,nz⟩ := another ring.2.1 sz x
  have yes : Together b x z := ⟨_,ring,hz⟩
  let cut := fun j => decide (Together b x j)
  obtain ⟨e,he,_,_,diff⟩ := bc _ hx cut ⟨z,ring.2.2.1 hz,nz,by simp [cut,yes]⟩
    ⟨y,hy,eq,by simp [cut,no]⟩
  have adj : Adj E (b.proj e.1) (b.proj e.2) := by
    obtain ⟨a,c⟩ := (b.retract e he).resolve_left (by grind)
    rw [a,c]
    exact .inl he
  have eq' : Together b x (b.proj e.1) ↔ Together b x (b.proj e.2) :=
    ⟨extend _ _ (b.port _) adj,extend _ _ (b.port _) adj.flip⟩
  exact diff (by simp only [cut,eq'])

#print axioms Lollipop.Assembly.common_cycle
end Lollipop.Assembly
