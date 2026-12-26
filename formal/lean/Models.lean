/-
  Explicit labelled lollipop and deleted-edge lollipop models.
  The clique occupies [0,p), the attachment vertex is p-1 and all other
  edges join successive indices from p-1 to n-1.
-/
import First

namespace Lollipop.Graph
set_option maxHeartbeats 1500000
variable {V : Type}

def model (n p : Nat) (del : Bool) (i j : Fin n) : Bool :=
  decide ((i.val < j.val ∧
    ((j.val < p ∧ ¬ (del = true ∧ i.val = 0 ∧ j.val + 1 = p)) ∨
      (p ≤ j.val ∧ i.val + 1 = j.val))) ∨
    (j.val < i.val ∧
    ((i.val < p ∧ ¬ (del = true ∧ j.val = 0 ∧ i.val + 1 = p)) ∨
      (p ≤ i.val ∧ j.val + 1 = i.val))))

theorem model_sym (n p : Nat) (del : Bool) (i j : Fin n) :
    model n p del i j = model n p del j i := by
  unfold model
  grind

theorem model_diag (n p : Nat) (del : Bool) (i : Fin n) :
    model n p del i i = false := by
  simp [model]

theorem model_succ {n p : Nat} {del : Bool} (hd : del = true → 4 ≤ p)
    (i j : Fin n) (s : i.val + 1 = j.val) :
    model n p del i j = true := by
  unfold model
  apply decide_eq_true
  cases del <;> simp at hd ⊢ <;> omega

/-- With a full vertex enumeration, every adjacency appears in at least
    one orientation. This direction does not require the list to be nodup. -/
theorem mem_edges_of_adj {A : V → V → Bool} (sym : ∀ i j, A i j = A j i)
    {xs : List V} {i j : V} (hi : i ∈ xs) (hj : j ∈ xs)
    (ne : i ≠ j) (hadj : A i j = true) :
    (i,j) ∈ edges A xs ∨ (j,i) ∈ edges A xs := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [edges]
    rcases List.mem_cons.mp hi with hx | him
    · subst x
      have hjm := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨hjm,hadj⟩,rfl⟩)))
    · rcases List.mem_cons.mp hj with hx | hjm
      · subst x
        exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨him,(sym j i).trans hadj⟩,rfl⟩)))
      · exact (ih him hjm).imp
          (fun h => List.mem_append.mpr (Or.inr h))
          (fun h => List.mem_append.mpr (Or.inr h))

def Reaches (E : List (Network.Edge V)) (i j : V) : Prop :=
  ∃ P : List (Network.Edge V), Network.Walk i j P ∧ ∀ e ∈ P, e ∈ E

theorem Reaches.refl (E : List (Network.Edge V)) (i : V) :
    Reaches E i i := ⟨[], .stop i, by simp⟩

theorem Reaches.trans {E : List (Network.Edge V)} {i j k : V}
    (h : Reaches E i j) (g : Reaches E j k) : Reaches E i k := by
  obtain ⟨P,hp,sp⟩ := h
  obtain ⟨Q,hq,sq⟩ := g
  exact ⟨P ++ Q, Network.concat_walk hp hq,
    fun e he => (List.mem_append.mp he).elim (sp e) (sq e)⟩

theorem Reaches.symm {E : List (Network.Edge V)} {i j : V}
    (h : Reaches E i j) : Reaches E j i := by
  obtain ⟨P,hp,sp⟩ := h
  exact ⟨P.reverse, Network.reverse_walk hp, fun e he => sp e (List.mem_reverse.mp he)⟩

theorem Reaches.single {E : List (Network.Edge V)} {i j : V}
    (edge : (i,j) ∈ E ∨ (j,i) ∈ E) : Reaches E i j := by
  rcases edge with h|h
  · exact ⟨[(i,j)], .next (.stop _), by simpa using h⟩
  · exact ⟨[(j,i)], .back (.stop _), by simpa using h⟩

/-- Any symmetric Boolean graph containing all consecutive edges is connected. -/
theorem connected_of_successive {n : Nat} {A : Fin n → Fin n → Bool}
    (sym : ∀ i j, A i j = A j i)
    (successive : ∀ i j : Fin n, i.val + 1 = j.val → A i j = true) :
    Network.Connected (edges A (List.finRange n)) := by
  intro u v
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
  let E := edges A (List.finRange n)
  have reach : ∀ k : Nat, ∀ hk : k < n, Reaches E z ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact Reaches.refl E z
    | succ k ih =>
      intro hk
      have h : k < n := by omega
      let i : Fin n := ⟨k,h⟩
      let j : Fin n := ⟨k+1,hk⟩
      have adj := successive i j rfl
      have ne : i ≠ j := Fin.ne_of_val_ne (by simp [i,j])
      exact (ih h).trans (Reaches.single
        (mem_edges_of_adj sym (List.mem_finRange i) (List.mem_finRange j) ne adj))
  exact (reach u.val u.isLt).symm.trans (reach v.val v.isLt)

/-- Connectivity only needs that deleting an edge does not break the
    consecutive spine. The theorem also applies when the tail is empty. -/
theorem model_connected {n p : Nat} {del : Bool} (hd : del = true → 4 ≤ p) :
    Network.Connected (edges (model n p del) (List.finRange n)) :=
  connected_of_successive (model_sym n p del) (model_succ hd)

theorem model_step_exists_unique {n p : Nat} {del : Bool} (hd : del = true → 4 ≤ p)
    (t : Fin n) :
    ∃ f : Fin n → Rat, Step (model n p del) (List.finRange n) t f ∧
      ∀ g, Step (model n p del) (List.finRange n) t g → g = f := by
  have h := Network.hitting_exists_unique (model_connected (n := n) hd) t
  simp only [step_iff (model_sym n p del) (model_diag n p del)
    (List.nodup_finRange n) List.mem_finRange]
  exact h

/-- A nonedge in an ordinary lollipop has at most one common neighbor.
    If the endpoints are x < y, then y is on the tail. Its successor
    cannot be adjacent to x, leaving only its predecessor. -/
theorem lollipop_common_ordered {n p : Nat} {x y z : Fin n}
    (lt : x.val < y.val) (miss : model n p false x y = false)
    (first : model n p false x z = true) (second : model n p false y z = true) :
    z.val + 1 = y.val := by
  simp [model] at miss first second
  omega

theorem lollipop_unique_common {n p : Nat} {x y a b : Fin n}
    (ne : x ≠ y) (miss : model n p false x y = false)
    (xa : model n p false x a = true) (ya : model n p false y a = true)
    (xb : model n p false x b = true) (yb : model n p false y b = true) :
    a = b := by
  apply Fin.ext
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt|gt
  · have ia := lollipop_common_ordered lt miss xa ya
    have ib := lollipop_common_ordered lt miss xb yb
    omega
  · rw [model_sym] at miss
    have ia := lollipop_common_ordered gt miss ya xa
    have ib := lollipop_common_ordered gt miss yb xb
    omega

/-- In D_p the missing edge (0,p-1) has two distinct common neighbors
    1 and 2. No injective relabelling can realize this in any L_q.
    This is uniform in n and q and includes D_4 at orders six and seven. -/
theorem deleted_not_lollipop {n p : Nat} (hp : 4 ≤ p) (hn : p ≤ n)
    (q : Nat) (σ : Fin n → Fin n) (inj : Function.Injective σ) :
    ¬ ∀ i j, model n p true i j = model n q false (σ i) (σ j) := by
  intro iso
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨p-1,by omega⟩
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨2,by omega⟩
  have xy : x ≠ y := Fin.ne_of_val_ne (by simp [x,y]; omega)
  have ab : a ≠ b := Fin.ne_of_val_ne (by simp [a,b])
  have miss : model n q false (σ x) (σ y) = false := by
    rw [← iso]
    simp [model,x,y] <;> omega
  have xa : model n q false (σ x) (σ a) = true := by
    rw [← iso]
    simp [model,x,a] <;> omega
  have ya : model n q false (σ y) (σ a) = true := by
    rw [← iso]
    simp [model,y,a] <;> omega
  have xb : model n q false (σ x) (σ b) = true := by
    rw [← iso]
    simp [model,x,b] <;> omega
  have yb : model n q false (σ y) (σ b) = true := by
    rw [← iso]
    simp [model,y,b] <;> omega
  exact ab (inj (lollipop_unique_common (fun e => xy (inj e)) miss xa ya xb yb))

#print axioms model_sym
#print axioms model_diag
#print axioms model_connected
#print axioms model_step_exists_unique
#print axioms deleted_not_lollipop
end Lollipop.Graph

