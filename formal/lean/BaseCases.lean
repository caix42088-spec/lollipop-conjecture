import Low
import Class8
namespace Lollipop.Census
open Rank.SmallOrder Graph.PathHit.Correction
set_option maxHeartbeats 2000000
theorem loc8 : Localization 8 := by
  intro V A xs g len hi
  have u : actual 8 (.D (deleted 8)) = 825 := by
    rw [actual_eq (by decide +kernel)]
    decide +kernel
  rw [u] at hi
  rcases classification8 g len with h|h|h|h
  · grind
  · exact ⟨.L 5,by simp [admitted,valid],h⟩
  · exact ⟨.L 4,by simp [admitted,valid],h⟩
  · exact ⟨.D 5,by simp [admitted,valid],h⟩

theorem eight : Claims 8 := from_localization (by decide) loc8

theorem order8 : Podium 8 5 4 5 false (4354/5) 842 825 := by
  have a : winner 8 = 5 := by decide +kernel
  have b : second 8 = .L 4 := by decide +kernel
  have c : deleted 8 = 5 := by decide +kernel
  have e := eight
  unfold Claims at e
  rw [a,b,c,actual_eq (by decide +kernel),actual_eq (by decide +kernel),
    actual_eq (by decide +kernel)] at e
  rw [show (val 8 (.L 5)).value = 4354/5 by decide +kernel,
    show (val 8 (.L 4)).value = 842 by decide +kernel,
    show (val 8 (.D 5)).value = 825 by decide +kernel] at e
  exact e

theorem base_cases {n : Nat} (lo : 6 ≤ n) (hi : n ≤ 8) : Claims n := by
  have h : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases h with rfl|rfl|rfl
  · exact six
  · exact seven
  · exact eight

#print axioms order8
#print axioms base_cases
end Lollipop.Census
