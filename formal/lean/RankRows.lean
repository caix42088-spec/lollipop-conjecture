import RankCounts
namespace Lollipop.Rank.Phase
open SmallOrder
set_option maxHeartbeats 1800000

/-- Entries of the printed table, in the same order. -/
def label (j n : Nat) : Entry :=
  match j with
  | 1 => .L (K n+1)
  | 2 => .L (K n)
  | 3 => .D (K n+1)
  | _ => .L (K n+2)

def onRow (j i : Nat) : Bool :=
  decide (runner (i+8) (K (i+8)) = label j (i+8))

def rows (j X : Nat) := (List.range X).countP (onRow j)

def weight (x : Bool) : Nat := if x then 1 else 0

private theorem indicators (i : Nat) :
    onRow 1 i = test 1 3 i ∧
    weight (onRow 1 i)+weight (onRow 2 i)=weight (test 2 0 i) ∧
    weight (onRow 3 i)+weight (onRow 4 i)+weight (test 2 0 i)=1 := by
  by_cases h : 11 ≤ i+8
  · let n := i+8
    obtain ⟨a,_,b,_⟩ := pivot_bounds (n:=(n:Int)) (by omega)
    rw [← K_pivot] at a b
    have e := R_r b
    have u : (R n (K n) < 3*K n-3) = cut n 1 3 := by unfold cut; rw [← K_pivot]; exact propext (by omega)
    have v : (R n (K n) < 6*K n) = cut n 2 0 := by unfold cut; rw [← K_pivot]; exact propext (by omega)
    have lo : 3*K n-3 ≤ 6*K n := by omega
    have w : 6*K n ≤ 10*K n-n-2 := by omega
    have eq : (i:Int)+8=(n:Int) := by omega
    have ok : n ≠ 6 ∧ n ≠ 7 := by omega
    have a₁ : test 1 3 i = decide (R n (K n) < 3*K n-3) := by unfold test; simp only [eq,u]
    have a₂ : test 2 0 i = decide (R n (K n) < 6*K n) := by unfold test; simp only [eq,v]
    rw [a₁,a₂]
    unfold onRow
    change decide (runner n (K n) = label 1 n) = _ ∧
      weight (decide (runner n (K n) = label 1 n))+weight (decide (runner n (K n) = label 2 n)) = _ ∧
      weight (decide (runner n (K n) = label 3 n))+weight (decide (runner n (K n) = label 4 n))+_ = _
    unfold runner
    rw [ite_eq_right ok.1,ite_eq_right ok.2]
    by_cases r : R n (K n) < 3*K n-3
    · have r' : R n (K n) < 6*K n := by omega
      simp [label,r,r',weight] <;> omega
    rw [ite_eq_right r]
    by_cases s : R n (K n) < 6*K n
    · simp [label,r,s,weight] <;> omega
    rw [ite_eq_right s]
    split <;> simp [label,r,s,weight] <;> omega
  · have l : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases l with rfl|rfl|rfl <;> decide +kernel

private theorem add_indicator {f g h : Nat → Bool}
    (e : ∀ i, weight (f i)+weight (g i)=weight (h i)) (xs : List Nat) :
    xs.countP f + xs.countP g = xs.countP h := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := e i
    cases a : f i <;> cases b : g i <;> cases c : h i <;>
      simp [a,b,c,weight] at hi ⊢ <;> omega

theorem row_formulas (X : Nat) :
    rows 1 X = count 1 3 X ∧
    rows 1 X+rows 2 X = count 2 0 X ∧
    rows 3 X+rows 4 X+count 2 0 X=X := by
  have h (xs : List Nat) :
      xs.countP (onRow 3)+xs.countP (onRow 4)+xs.countP (test 2 0)=xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have e := (indicators i).2.2
      cases a : onRow 3 i <;> cases b : onRow 4 i <;> cases c : test 2 0 i <;>
        simp [a,b,c,weight] at e ⊢ <;> omega
  unfold rows count
  refine ⟨?_,add_indicator (fun i => (indicators i).2.1) _,(h _).trans List.length_range⟩
  rw [show onRow 1=test 1 3 from funext (fun i => (indicators i).1)]

theorem rare_count (X : Nat) : rows 4 X ≤ 3*(X+7).sqrt := by
  let f := fun n : Nat => decide (8 ≤ n ∧ runner n (K n) = Entry.L (K n+2))
  have eq : f ∘ (fun i => 8+i) = onRow 4 := by
    funext i
    simp [f,onRow,label,Nat.add_comm 8 i]
  have h := Rare.count_bound (X+7)
  change ((List.range (X+7+1)).filter f).length ≤ _ at h
  rw [← List.countP_eq_length_filter,show X+7+1=8+X by omega,List.range_add,
    List.countP_append,List.countP_map,eq] at h
  unfold rows
  omega

#print axioms row_formulas
#print axioms rare_count
end Lollipop.Rank.Phase
