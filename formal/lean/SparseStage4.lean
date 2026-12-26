import SparseBase
namespace Lollipop.SparseCore
open Census
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
theorem link4_0_0 : Links 3 0 G3_0_0 := by
  refine ⟨[(0, [0, 1, 2, 3]), (0, [0, 1, 2, 3]), (0, [0, 1, 3, 2]), (0, [0, 1, 2, 3]), (0, [0, 2, 3, 1]), (0, [0, 2, 1, 3]), (0, [0, 3, 1, 2]), (0, [0, 1, 2, 3])], ?_⟩
  decide +kernel
theorem link4_1_0 : Links 3 1 G3_1_0 := by
  refine ⟨[(0, [0, 1, 2, 3]), (1, [0, 1, 2, 3]), (2, [0, 1, 3, 2]), (0, [1, 0, 2, 3]), (2, [0, 2, 3, 1]), (0, [2, 0, 1, 3]), (1, [0, 3, 1, 2]), (0, [1, 2, 0, 3])], ?_⟩
  decide +kernel
theorem link4_2_0 : Links 3 2 G3_2_0 := by
  refine ⟨[(0, [0, 1, 2, 3]), (0, [1, 0, 2, 3]), (0, [1, 0, 3, 2]), (0, [1, 0, 2, 3]), (1, [0, 2, 3, 1]), (2, [1, 2, 3, 0]), (2, [1, 3, 2, 0]), (0, [1, 2, 3, 0])], ?_⟩
  decide +kernel
theorem link4_3_0 : Links 3 3 G3_3_0 := by
  refine ⟨[(0, [1, 2, 0, 3]), (0, [1, 3, 0, 2]), (0, [1, 2, 3, 0]), (0, [2, 3, 0, 1]), (0, [2, 1, 3, 0]), (0, [3, 1, 2, 0]), (1, [1, 2, 3, 0])], ?_⟩
  decide +kernel
theorem stage4 : Stage 3 := by
  intro a ha
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact first link4_0_0 (finish)
  · exact first link4_1_0 (finish)
  · exact first link4_2_0 (finish)
  · exact first link4_3_0 (finish)
  · exact finish
  · exact finish
#print axioms stage4
end Lollipop.SparseCore
