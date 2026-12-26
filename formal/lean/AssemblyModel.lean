/-
  Reconstruct the canonical labelled adjacency matrix from the actual
  core and chain. The possible deleted edge joins the first and last
  core coordinates. No graph isomorphism certificate is assumed.
-/
import AssemblyChain
import Classify
namespace Lollipop.Assembly.Forest
open Network Local Graph
set_option maxHeartbeats 3000000
variable {V : Type} {A : V → V → Bool} {vs xs : List V}
    {E : List (Edge V)} {b : Piece E} {r z x y : V}

theorem adj_table (g : Census.Valid A vs) (x y : V) :
    Adj (edges A vs) x y ↔ A x y = true := by
  constructor
  · rintro (h|h)
    · exact Census.edge_mem vs h
    · exact (g.sym x y).trans (Census.edge_mem vs h)
  · intro h
    have ne : x ≠ y := by intro e; subst y; rw [g.diag] at h; cases h
    exact mem_edges_of_adj g.sym (g.full x) (g.full y) ne h

theorem steps_at (h : Steps E r xs) (k : Nat) (lt : k+1 < (r::xs).length) :
    Adj E (r::xs)[k] (r::xs)[k+1] := by
  induction xs generalizing r k with
  | nil => simp at lt
  | cons y ys ih =>
    rw [Steps] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [List.getElem_cons_succ,List.getElem_cons_succ]
      exact ih h.2 k (by simp at lt ⊢; omega)

theorem pair_indices (ys l t : List V) (e : ys = l ++ x::y::t) :
    ∃ k, ∃ hk : k+1 < ys.length, ys[k] = x ∧ ys[k+1] = y := by
  subst ys
  refine ⟨l.length,by simp,?_,?_⟩
  · rw [List.getElem_append_right (by omega)]
    simp
  · rw [List.getElem_append_right (by omega)]
    simp

theorem ordered_positions {cs : List V} {i j : Nat}
    (nd : (cs ++ r::xs).Nodup)
    (hi : i < (cs ++ r::xs).length) (hj : j < (cs ++ r::xs).length)
    (lt : i < j) (h : consecutive r xs (cs ++ r::xs)[i] (cs ++ r::xs)[j]) :
    i + 1 = j := by
  obtain ⟨l,t,eq⟩ := h
  rcases eq with e|e
  · have f : cs ++ r::xs = (cs ++ l) ++ (cs ++ r::xs)[i]::(cs ++ r::xs)[j]::t :=
      by rw [List.append_assoc]; exact congrArg (List.append cs) e
    obtain ⟨k,hk,a,c⟩ := pair_indices _ _ _ f
    have := nd.getElem_inj.mp a
    have := nd.getElem_inj.mp c
    omega
  · have f : cs ++ r::xs = (cs ++ l) ++ (cs ++ r::xs)[j]::(cs ++ r::xs)[i]::t :=
      by rw [List.append_assoc]; exact congrArg (List.append cs) e
    obtain ⟨k,hk,a,c⟩ := pair_indices _ _ _ f
    have := nd.getElem_inj.mp a
    have := nd.getElem_inj.mp c
    omega

theorem step_tail (cs : List V) (steps : Steps E r xs)
    (i : Nat) (hi : cs.length ≤ i) (hj : i+1 < (cs ++ r::xs).length) :
    Adj E (cs ++ r::xs)[i] (cs ++ r::xs)[i+1] := by
  rw [List.getElem_append_right hi,List.getElem_append_right (by omega)]
  have len : i-cs.length+1 < (r::xs).length := by
    rw [List.length_append] at hj; omega
  have a := steps_at steps (i-cs.length) len
  simpa only [show i-cs.length+1 = i+1-cs.length by omega] using a

theorem full_perm (g : Census.Valid A vs) {ys : List V} (nd : ys.Nodup) (all : ∀ i, i ∈ ys) :
    ys.Perm vs := by
  obtain ⟨l,p⟩ := split_sublist nd (E := vs) (fun i _ => g.full i)
  have le := g.nd.length_le_of_subset (show vs ⊆ ys from fun {i} _ => all i)
  have h := p.length_eq
  rw [List.length_append] at h
  have eq : l = [] := List.length_eq_zero_iff.mp (by omega)
  rw [eq,List.append_nil] at p
  exact p.symm

theorem core_ordering (hr : r ∈ b.ports) (hz : z ∈ b.ports) (hne : z ≠ r) :
    ∃ cs : List V, (cs ++ [r]).Perm b.ports ∧ ∃ tail, cs = z::tail := by
  classical
  let ys := b.ports.erase r
  have mem : z ∈ ys := (List.mem_erase_of_ne hne).mpr hz
  have p : (z :: ys.erase z).Perm ys := (List.perm_cons_erase mem).symm
  exact ⟨z::ys.erase z, (p.append_right [r]).trans
    (List.perm_append_comm.trans (List.perm_cons_erase hr).symm),_,rfl⟩

theorem chain_perm (g : Census.Valid A vs) (ch : Chain b r xs)
    {cs : List V} (p : (cs ++ [r]).Perm b.ports) :
    (cs ++ r::xs).Perm vs := by
  have eq : cs ++ r::xs = (cs ++ [r]) ++ xs := by simp
  rw [eq]
  apply full_perm g
  · apply List.nodup_append.mpr
    refine ⟨p.nodup_iff.mpr b.distinct,ch.distinct,?_⟩
    intro i hi j hj e
    subst j
    exact ch.outside i hj (p.mem_iff.mp hi)
  · intro i
    rcases ch.full i with h|h
    · exact List.mem_append.mpr (Or.inl (p.mem_iff.mpr h))
    · exact List.mem_append.mpr (Or.inr h)

theorem port_iff (ch : Chain b r xs) {cs : List V}
    (p : (cs ++ [r]).Perm b.ports) {i : Nat} (hi : i < (cs ++ r::xs).length) :
    (cs ++ r::xs)[i] ∈ b.ports ↔ i < b.ports.length := by
  have e : b.ports.length = cs.length + 1 := by simpa using p.length_eq.symm
  by_cases left : i < cs.length
  · rw [List.getElem_append_left left]
    exact ⟨fun _ => by omega, fun _ =>
      p.mem_iff.mp (List.mem_append.mpr (Or.inl (List.getElem_mem left)))⟩
  · rw [List.getElem_append_right (by omega)]
    by_cases same : i = cs.length
    · subst i
      simp [ch.root,e]
    · have id : i - cs.length = i - (cs.length + 1) + 1 := by omega
      have h : i - (cs.length + 1) < xs.length := by
        simp only [List.length_append,List.length_cons] at hi
        omega
      have idx : i - cs.length < (r::xs).length := by simp; omega
      have y : (r::xs)[i-cs.length] = xs[i-(cs.length+1)] := by
        simpa only [id] using
          (List.getElem_cons_succ r xs (i-(cs.length+1)) (by simp; omega))
      rw [y]
      have n := ch.outside _ (List.getElem_mem h)
      exact ⟨fun a => False.elim (n a), fun _ => by omega⟩

theorem at_root {cs : List V} (nd : (cs ++ r::xs).Nodup)
    {i : Nat} (hi : i < (cs ++ r::xs).length) :
    (cs ++ r::xs)[i] = r ↔ i = cs.length := by
  have h : cs.length < (cs ++ r::xs).length := by simp
  have e : (cs ++ r::xs)[cs.length] = r := by
    rw [List.getElem_append_right (by omega)]
    simp
  exact (show (cs ++ r::xs)[i] = r ↔ (cs ++ r::xs)[i] = (cs ++ r::xs)[cs.length]
    by rw [e]).trans nd.getElem_inj

theorem at_zero {cs : List V} (nd : (cs ++ r::xs).Nodup)
    (first : ∃ tail, cs = z::tail) {i : Nat} (hi : i < (cs ++ r::xs).length) :
    (cs ++ r::xs)[i] = z ↔ i = 0 := by
  obtain ⟨tail,eq⟩ := first
  subst cs
  have h : 0 < (z::tail ++ r::xs).length := by simp
  have e : (z::tail ++ r::xs)[0] = z := rfl
  exact (show (z::tail ++ r::xs)[i] = z ↔
    (z::tail ++ r::xs)[i] = (z::tail ++ r::xs)[0] by rw [e]).trans nd.getElem_inj

def CoreMatches (A : V → V → Bool) (b : Piece E) (r z : V) (del : Bool) : Prop :=
  ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
    (A i j = true ↔ ¬(del = true ∧ ((i=z ∧ j=r) ∨ (i=r ∧ j=z))))

theorem upper_entry (g : Census.Valid A vs) {b : Piece (edges A vs)} (ch : Chain b r xs)
    {cs : List V} (p : (cs ++ [r]).Perm b.ports) (first : ∃ tail, cs = z::tail)
    {del : Bool} (core : CoreMatches A b r z del) {i j : Nat}
    (hi : i < (cs ++ r::xs).length) (hj : j < (cs ++ r::xs).length)
    (lt : i < j) :
    A (cs ++ r::xs)[i] (cs ++ r::xs)[j] = true ↔
      (j < b.ports.length ∧ ¬ (del = true ∧ i = 0 ∧ j+1 = b.ports.length)) ∨
      (b.ports.length ≤ j ∧ i+1 = j) := by
  have nd := (chain_perm g ch p).nodup_iff.mpr g.nd
  have e : b.ports.length = cs.length + 1 := by simpa using p.length_eq.symm
  by_cases small : j < b.ports.length
  · have ai := (port_iff ch p hi).mpr (by omega)
    have aj := (port_iff ch p hj).mpr small
    have ne : (cs ++ r::xs)[i] ≠ (cs ++ r::xs)[j] :=
      fun h => Nat.ne_of_lt lt (nd.getElem_inj.mp h)
    rw [core _ ai _ aj ne, at_zero nd first hi, at_root nd hj,
      at_root nd hi, at_zero nd first hj]
    grind
  · rw [← adj_table g]
    constructor
    · intro edge
      rcases ch.only _ _ edge with both|tail
      · exact False.elim (small ((port_iff ch p hj).mp both.2))
      · exact Or.inr ⟨by omega, ordered_positions nd hi hj lt tail⟩
    · rintro (h|⟨_,f⟩)
      · exact False.elim (small h.1)
      · subst j
        exact step_tail cs ch.steps i (by omega) hj

theorem table_from_order {n p : Nat} {del : Bool} {ys : List V}
    (g : Census.Valid A vs) (len : ys.length = n)
    (upper : ∀ i j : Nat, ∀ hi : i < ys.length, ∀ hj : j < ys.length, i < j →
      (A ys[i] ys[j] = true ↔
        (j < p ∧ ¬(del = true ∧ i = 0 ∧ j+1 = p)) ∨ (p ≤ j ∧ i+1 = j))) :
    Census.tab A ys = Census.form n p del := by
  have relation (i j : Nat) (hi : i < ys.length) (hj : j < ys.length) :
      A ys[i] ys[j] = model n p del ⟨i,by omega⟩ ⟨j,by omega⟩ := by
    by_cases eq : i = j
    · subst j; rw [g.diag,model_diag]
    apply Bool.eq_iff_iff.mpr
    unfold model
    rw [decide_eq_true_iff]
    by_cases lt : i < j
    · have := upper i j hi hj lt
      simp only
      grind
    · rw [g.sym]
      have := upper j i hj hi (by omega)
      simp only
      grind
  unfold Census.form Census.tab
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  rw [List.getElem_map,List.getElem_map]
  apply List.ext_getElem
  · simp [len]
  intro j hx hy
  simp only [List.getElem_map,List.getElem_finRange]
  exact relation i j (by simpa using hi) (by simpa using hx)

theorem chain_model (g : Census.Valid A vs) {b : Piece (edges A vs)}
    (ch : Chain b r xs) (hz : z ∈ b.ports) (hne : z ≠ r) (del : Bool)
    (core : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
      (A i j = true ↔ ¬(del = true ∧ ((i=z ∧ j=r) ∨ (i=r ∧ j=z))))) :
    Census.IsModel A vs vs.length b.ports.length del := by
  obtain ⟨cs,p,first⟩ := core_ordering ch.root hz hne
  have perm := chain_perm g ch p
  refine ⟨cs ++ r::xs,perm,table_from_order g perm.length_eq ?_⟩
  intro i j hi hj lt
  exact upper_entry g ch p first core hi hj lt

theorem clique_chain (g : Census.Valid A vs) {b : Piece (edges A vs)}
    (ch : Chain b r xs) (big : 2 ≤ b.ports.length)
    (complete : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → A i j = true) :
    Census.IsModel A vs vs.length b.ports.length false := by
  obtain ⟨z,hz,hne⟩ := another b.distinct big r
  apply chain_model g ch hz hne false
  intro i hi j hj ne
  simp [complete i hi j hj ne]

#print axioms chain_model
#print axioms clique_chain
end Lollipop.Assembly.Forest

