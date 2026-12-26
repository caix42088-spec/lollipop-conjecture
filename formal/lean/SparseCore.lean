import SparseStage1
import SparseStage2
import SparseStage3
import SparseStage4
import SparseStage5
import SparseStage6
import SparseStage7
import SparseStage8

namespace Lollipop.SparseCore

set_option linter.unusedVariables false in
theorem cover {V : Type} (xs : List V) (A : V → V → Bool) (sym : ∀ i j, A i j=A j i)
    (irr : ∀ i, A i i=false) (nd : xs.Nodup) (lo : 5 ≤ xs.length) (hi : xs.length ≤ 8)
    {a : Nat} (loA : 2≤a) (hiA : a≤5)
    (count : Local.pairs (fun i j => if A i j then 0 else 1) xs = (a:Rat)) :
    ∃ ys, xs.Perm ys ∧ Census.tab A ys ∈ pool xs.length a := by
  have g₁ : Covered 1 := advance start stage1
  have g₂ : Covered 2 := advance g₁ stage2
  have g₃ : Covered 3 := advance g₂ stage3
  have g₄ : Covered 4 := advance g₃ stage4
  have g₅ : Covered 5 := advance g₄ stage5
  have g₆ : Covered 6 := advance g₅ stage6
  have g₇ : Covered 7 := advance g₆ stage7
  have g₈ : Covered 8 := advance g₇ stage8
  have g : Covered xs.length := by
    have c : xs.length=5 ∨ xs.length=6 ∨ xs.length=7 ∨ xs.length=8 := by omega
    rcases c with e|e|e|e
    · rw [e]; exact @g₅
    · rw [e]; exact @g₆
    · rw [e]; exact @g₇
    · rw [e]; exact @g₈
  exact g A sym irr xs rfl a hiA count

#print axioms cover
end Lollipop.SparseCore