import SparseBase
namespace Lollipop.SparseCore
open Census
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
theorem link1_0_0 : Links 0 0 G0_0_0 := by
  refine ⟨[(0, [0])], ?_⟩
  decide +kernel
theorem stage1 : Stage 0 := by
  intro a ha
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact first link1_0_0 (finish)
  · exact finish
  · exact finish
  · exact finish
  · exact finish
  · exact finish
#print axioms stage1
end Lollipop.SparseCore
