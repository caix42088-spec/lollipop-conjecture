import SparseBase
namespace Lollipop.SparseCore
open Census
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
theorem link3_0_0 : Links 2 0 G2_0_0 := by
  refine ⟨[(0, [0, 1, 2]), (0, [0, 1, 2]), (0, [0, 2, 1]), (0, [0, 1, 2])], ?_⟩
  decide +kernel
theorem link3_1_0 : Links 2 1 G2_1_0 := by
  refine ⟨[(0, [0, 1, 2]), (0, [1, 0, 2]), (0, [2, 0, 1]), (0, [1, 2, 0])], ?_⟩
  decide +kernel
theorem stage3 : Stage 2 := by
  intro a ha
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact first link3_0_0 (finish)
  · exact first link3_1_0 (finish)
  · exact finish
  · exact finish
  · exact finish
  · exact finish
#print axioms stage3
end Lollipop.SparseCore
