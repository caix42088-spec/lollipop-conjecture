import SparsePool
import Local

namespace Lollipop.SparseCore
open Census
set_option maxHeartbeats 2200000
variable {V : Type} {n a : Nat} {m : Adj}

def candidates (n a : Nat) := (rows n).filter fun r => decide (a+r.count false ≤ 5)

def verify (n a : Nat) (m : Adj) : List (List Bool) → List Code → Bool
  | [], [] => true
  | r::rs, c::cs => good n (pool (n+1) (a+r.count false)) m r c && verify n a m rs cs
  | _, _ => false

def Links (n a : Nat) (m : Adj) : Prop := ∃ cs, verify n a m (candidates n a) cs = true

def Stage (n : Nat) : Prop := ∀ a, a ≤ 5 → ∀ m ∈ pool n a, Links n a m

private theorem sound {rs : List (List Bool)} {cs : List Code}
    (ok : verify n a m rs cs = true) :
    ∀ r ∈ rs, ∃ p, p.Perm (List.range (n+1)) ∧
      reorder (enlarge m r) p ∈ pool (n+1) (a+r.count false) := by
  induction rs generalizing cs with
  | nil => simp
  | cons r rs ih =>
    cases cs with
    | nil => simp [verify] at ok
    | cons c cs =>
      obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · subst x
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨c.2,List.isPerm_iff.mp h₁,List.mem_of_getElem? (eq_of_beq h₂)⟩
      exact ih k _ e

def lost (A : V → V → Bool) (xs : List V) :=
  Local.pairs (fun i j => if A i j then 0 else 1) xs

private theorem to_count (xs : List V) (f : V → Bool) :
    Local.total xs (fun i => if f i then 0 else 1) = ((xs.map f).count false:Rat) := by
  induction xs with
  | nil => simp [Local.total]
  | cons x xs ih =>
    rw [Local.cons_total,ih]
    cases e : f x <;> simp [e] <;> grind

private theorem count_exists (A : V → V → Bool) (xs : List V) : ∃ b : Nat, lost A xs=b := by
  induction xs with
  | nil => exact ⟨0,by simp [lost,Local.pairs]⟩
  | cons x xs ih =>
    obtain ⟨b,e⟩ := ih
    exact ⟨b+(xs.map (A x)).count false,by
      unfold lost at *
      rw [Local.pairs,e,to_count]
      grind⟩

def Covered (n : Nat) : Prop :=
  ∀ {V : Type} (A : V → V → Bool), (∀ i j, A i j=A j i) → (∀ i, A i i=false) →
  ∀ (xs : List V), xs.length=n → ∀ a : Nat, a≤5 → lost A xs=a →
    ∃ ys, xs.Perm ys ∧ tab A ys ∈ pool n a

theorem start : Covered 0 := by
  intro V A sym diag xs e a ha l
  have z := List.eq_nil_of_length_eq_zero e
  subst xs
  have h : a=0 := Rat.natCast_inj.mp (by simp [lost,Local.pairs] at l; grind)
  subst a
  exact ⟨[],.refl _,.head _⟩

theorem advance (prev : Covered n) (step : Stage n) : Covered (n+1) := by
  intro V A sym diag xs len a ha l
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have len' : xs.length=n := by simpa using len
    obtain ⟨b,e⟩ := count_exists A xs
    have cnt : b+(xs.map (A x)).count false=a := by
      unfold lost at e l
      rw [Local.pairs,e,to_count] at l
      exact Rat.natCast_inj.mp (by grind)
    obtain ⟨ys,perm,gm⟩ := prev A sym diag xs len' b (by omega) e
    have map := perm.map (A x)
    have y : b+(ys.map (A x)).count false=a := by rw [← map.count_eq]; exact cnt
    have yn : ys.length=n := perm.length_eq.symm.trans len'
    obtain ⟨cs,c⟩ := step b (by omega) _ gm
    have hr := rows_cover (ys.map (A x))
    rw [List.length_map,yn] at hr
    obtain ⟨p,hp,hs⟩ := sound c (ys.map (A x)) (List.mem_filter.mpr
      ⟨hr,by simpa only [y,decide_eq_true_eq] using ha⟩)
    rw [y,← grow sym diag] at hs
    have hp' : p.Perm (List.range (x::ys).length) := by rw [List.length_cons,yn]; exact hp
    rw [reorder_tab A _ x hp'] at hs
    exact ⟨_, (perm.cons x).trans (pick_perm _ x hp').symm,hs⟩

#print axioms advance
end Lollipop.SparseCore