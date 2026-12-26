import Statement
import Class6
import Class7
namespace Lollipop.Census
open Graph
set_option maxHeartbeats 3000000

theorem order6 : Podium 6 4 2 4 false 224 223 213 := by
  refine ⟨by decide,?_,?_,?_,by decide,?_⟩
  · intro _; have := example6_448; grind
  · intro _; have := example6_446; grind
  · intro _; have := example6_426; grind
  intro V A xs g len
  rcases classification6 g len with h|⟨q,mem,iso,e⟩
  · exact ⟨.inr (.inr (by grind)),fun _ => .inr (by grind)⟩
  simp only [targets6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> dsimp only at iso e
  · exact ⟨.inl ⟨iso,by grind⟩,fun h => False.elim (h ⟨4,by decide,by decide,iso⟩)⟩
  · exact ⟨.inr (.inl ⟨iso,by grind⟩),fun h => False.elim (h ⟨2,by decide,by decide,iso⟩)⟩
  · exact ⟨.inr (.inr (by grind)),fun h => False.elim (h ⟨3,by decide,by decide,iso⟩)⟩
  · exact ⟨.inr (.inr (by grind)),fun _ => .inl ⟨iso,by grind⟩⟩

theorem order7 : Podium 7 4 4 4 true (933/2) 432 432 := by
  have val : (933:Rat)/2*2=933 := by decide +kernel
  refine ⟨by decide,?_,?_,?_,by decide +kernel,?_⟩
  · intro _; have := example7_933; grind
  · intro _; have := example7_864; grind
  · intro _; have := example7_864; grind
  intro V A xs g len
  rcases classification7 g len with h|⟨q,mem,iso,e⟩
  · exact ⟨.inr (.inr (by grind)),fun _ => .inr (by grind)⟩
  simp only [targets7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> dsimp only at iso e
  · exact ⟨.inl ⟨iso,by grind⟩,fun h => False.elim (h ⟨4,by decide,by decide,iso⟩)⟩
  · exact ⟨.inr (.inl ⟨iso,by grind⟩),fun _ => .inl ⟨iso,by grind⟩⟩

#print axioms order6
#print axioms order7
end Lollipop.Census
