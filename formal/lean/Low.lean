import Global
import Small
namespace Lollipop.Census
open Rank.SmallOrder Graph.PathHit.Correction
set_option maxHeartbeats 2000000
theorem loc6 : Localization 6 := by
  intro V A xs g len hi
  have u : actual 6 (.D (deleted 6)) = 213 := by
    rw [actual_eq (by decide +kernel)]
    decide +kernel
  rw [u] at hi
  rcases classification6 g len with h|⟨q,mem,iso,e⟩
  · grind
  simp only [targets6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact ⟨.L 4,by simp [admitted,valid],iso⟩
  · exact ⟨.L 2,by simp [admitted,valid],iso⟩
  · exact ⟨.L 3,by simp [admitted,valid],iso⟩
  · exact ⟨.D 4,by simp [admitted,valid],iso⟩

theorem loc7 : Localization 7 := by
  intro V A xs g len hi
  have u : actual 7 (.D (deleted 7)) = 432 := by
    rw [actual_eq (by decide +kernel)]
    decide +kernel
  rw [u] at hi
  rcases classification7 g len with h|⟨q,mem,iso,e⟩
  · grind
  simp only [targets7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨.L 4,by simp [admitted,valid],iso⟩
  · exact ⟨.D 4,by simp [admitted,valid],iso⟩

theorem six : Claims 6 := from_localization (by decide) loc6
theorem seven : Claims 7 := from_localization (by decide) loc7
#print axioms six
#print axioms seven
end Lollipop.Census
