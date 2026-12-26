/-
  Sharper one-sided deductions for the constant and linear terms of
  a projected block. All estimates are over the original graph.
-/
import AssemblyMissing
namespace Lollipop.Assembly
open Network Local Graph Reduction
set_option maxHeartbeats 2200000

theorem T_linear (N j : Nat) (fit : j ≤ N) :
    3*Budget.T N j ≤ (4*(j:Rat)-1)*S N j := by
  have le := Budget.q_le N j fit
  have eq : (4*(j:Rat)-1)*Blocks.s6 ((N:Rat)+1) j - 3*Q6 N j =
      (j:Rat)*((j:Rat)-1)*((j:Rat)+1)*((j:Rat)+2) := by
    unfold Blocks.s6 Q6
    grind
  by_cases h : j = 0
  · subst j
    simp [Budget.T,S,Blocks.s6] <;> grind
  have p := Rat.natCast_le_natCast.mpr (show 1 ≤ j by omega)
  have nn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=j))
    (show 0 ≤ (j:Rat)-1 by grind)) (show 0 ≤ (j:Rat)+1 by grind)) (show 0 ≤ (j:Rat)+2 by grind)
  unfold S
  grind
end Lollipop.Assembly
