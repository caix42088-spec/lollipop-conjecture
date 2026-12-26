import Init
/- Unlabelled graph generation with kernel-checked relabelling certificates.
   Tables contain the entire symmetric Boolean relation, not just its degree
   sequence or a hash. Labels are arbitrary elements of any Type. -/
namespace Lollipop.Census
set_option maxHeartbeats 3000000
variable {V α β : Type}

abbrev Mat (α : Type) := List (List α)
abbrev Adj := Mat Bool
def tab (f : V → V → α) (xs : List V) : Mat α :=
  xs.map fun i => xs.map (f i)
def rows : Nat → Mat Bool
  | 0 => [[]]
  | n+1 => (rows n).map (false :: ·) ++ (rows n).map (true :: ·)

theorem rows_cover (r : List Bool) : r ∈ rows r.length := by
  induction r with
  | nil => simp [rows]
  | cons b r ih => cases b <;> simp [rows, ih]

def enlarge (a : Adj) (r : List Bool) : Adj :=
  (false::r) :: r.zipWith List.cons a

theorem grow {A : V → V → Bool} (sym : ∀ i j, A i j = A j i)
    (diag : ∀ i, A i i = false) (x : V) (xs : List V) :
    tab A (x::xs) = enlarge (tab A xs) (xs.map (A x)) := by
  have aux (ys : List V) :
      ys.map (fun i => A i x :: xs.map (A i)) =
        (ys.map (A x)).zipWith List.cons (ys.map (fun i => xs.map (A i))) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, ih, sym y x]
  simp only [enlarge, tab, List.map_cons, diag, aux]
  rfl

def pick (xs : List α) (p : List Nat) (a : α) : List α := p.map (fun i => xs.getD i a)

theorem pick_all (xs : List α) (a : α) : pick xs (List.range xs.length) a = xs := by
  apply List.ext_getElem
  · simp [pick]
  · intro i _ hi
    simp only [pick, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]

theorem pick_perm {p : List Nat} (xs : List α) (a : α)
    (ok : p.Perm (List.range xs.length)) : (pick xs p a).Perm xs := by
  have h := ok.map (fun i => xs.getD i a)
  change (pick xs p a).Perm (pick xs (List.range xs.length) a) at h
  rwa [pick_all] at h

theorem pick_map {p : List Nat} (xs : List α) (a : α) (f : α → β) (b : β)
    (ok : p.Perm (List.range xs.length)) :
    pick (xs.map f) p b = (pick xs p a).map f := by
  unfold pick
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp (ok.mem_iff.mp hi)
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

def reorder (m : Adj) (p : List Nat) : Adj :=
  (pick m p []).map (fun r => pick r p false)

theorem reorder_tab {p : List Nat} (A : V → V → Bool) (xs : List V) (a : V)
    (ok : p.Perm (List.range xs.length)) :
    reorder (tab A xs) p = tab A (pick xs p a) := by
  unfold reorder tab
  rw [pick_map xs a _ _ ok, List.map_map]
  apply List.map_congr_left
  intro i _
  exact pick_map xs a _ _ ok

def Covers (n : Nat) (pool : List Adj) : Prop :=
  ∀ {V : Type} (A : V → V → Bool), (∀ i j, A i j = A j i) →
    (∀ i, A i i = false) → ∀ xs : List V, xs.length = n →
      ∃ ys, ys.Perm xs ∧ tab A ys ∈ pool

theorem start : Covers 0 [[]] := by
  intro V A sym diag xs len
  cases xs with
  | nil => exact ⟨[], .refl _, .head _⟩
  | cons => simp at len

/-- An index and a permutation for each possible row, including the empty
    neighbourhood. No completeness assumption on the generator is used. -/
abbrev Code := Nat × List Nat
def good (n : Nat) (pool : List Adj) (m : Adj) (r : List Bool) (c : Code) : Bool :=
  c.2.isPerm (List.range (n+1)) && pool[c.1]? == some (reorder (enlarge m r) c.2)

def checkRows (n : Nat) (pool : List Adj) (m : Adj) : List (List Bool) → List Code → Bool
  | [], [] => true
  | r::rs, c::cs => good n pool m r c && checkRows n pool m rs cs
  | _, _ => false

theorem checked {n : Nat} {pool : List Adj} {m : Adj} {rs : List (List Bool)} {cs : List Code}
    (ok : checkRows n pool m rs cs = true) :
    ∀ r ∈ rs, ∃ p : List Nat, p.Perm (List.range (n+1)) ∧ reorder (enlarge m r) p ∈ pool := by
  induction rs generalizing cs with
  | nil => simp
  | cons r rs ih =>
    cases cs with
    | nil => simp [checkRows] at ok
    | cons c cs =>
      obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · subst x
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        refine ⟨c.2, List.isPerm_iff.mp h₁, ?_⟩
        exact List.mem_of_getElem? (eq_of_beq h₂)
      · exact ih k _ e

def Links (n : Nat) (pool : List Adj) (m : Adj) : Prop :=
  ∃ cs, checkRows n pool m (rows n) cs = true

theorem advance {n : Nat} {prev pool : List Adj} (base : Covers n prev)
    (steps : ∀ m ∈ prev, Links n pool m) : Covers (n+1) pool := by
  intro V A sym diag xs len
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have l : xs.length = n := by simpa using len
    obtain ⟨ys,hys,hm⟩ := base A sym diag xs l
    obtain ⟨cs,hc⟩ := steps _ hm
    have hr := rows_cover (ys.map (A x))
    rw [List.length_map,hys.length_eq,l] at hr
    obtain ⟨p,hp,hs⟩ := checked hc _ hr
    rw [← grow sym diag] at hs
    have hp' : p.Perm (List.range (x::ys).length) := by
      rw [List.length_cons,hys.length_eq,l]
      exact hp
    rw [reorder_tab A _ x hp'] at hs
    exact ⟨_, (pick_perm _ x hp').trans (.cons x hys), hs⟩

/-- Combine ranges of checked tables without expanding their entries. -/
theorem joined {P : α → Prop} {a b : List α}
    (l : ∀ x ∈ a, P x) (r : ∀ x ∈ b, P x) : ∀ x ∈ a++b, P x := by
  intro x hx
  exact (List.mem_append.mp hx).elim (l x) (r x)

theorem first {P : α → Prop} {a : α} {b : List α}
    (l : P a) (r : ∀ x ∈ b, P x) : ∀ x ∈ a::b, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with h|h
  · exact h.symm ▸ l
  · exact r x h

theorem finish {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

#print axioms advance
end Lollipop.Census
