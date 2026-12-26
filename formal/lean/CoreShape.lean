import SingleCore
import RankChain
import AssemblyModel

namespace Lollipop.Assembly
open Local Graph Network Forest Rank.SmallOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool} {N : Nat}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V}

theorem Core.single (c : Core g N b i) (len : vs.length=N+1) : Single vs b := by
  have eq := c.2.2.2.2.2
  refine ⟨g.nd,g.full,?_⟩
  rw [len]
  grind

theorem Core.chain (c : Core g N b i) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ r xs, Chain b r xs := large_chain c.1 len c.2.1 high (c.single len)

theorem Core.counts (c : Core g N b i) :
    145 ≤ b.ports.length ∧ 145 ≤ N+1 ∧ N+1 ≤ 2*b.ports.length ∧
    3*b.ports.length ≤ 2*(N+1) ∧ 6+b.ports.length ≤ N+1 := by
  obtain ⟨_,big,lo,hi,_⟩ := c
  unfold width at big lo hi
  have h₁ : 145 ≤ b.ports.length := Rat.natCast_le_natCast.mp (by grind)
  have h₂ : N+1 ≤ 2*b.ports.length := Rat.natCast_le_natCast.mp (by grind)
  have h₃ : 3*b.ports.length ≤ 2*(N+1) := Rat.natCast_le_natCast.mp (by grind)
  omega

theorem Core.entries (c : Core g N b i) :
    admitted (N+1) (.L b.ports.length) ∧ admitted (N+1) (.D b.ports.length) := by
  obtain ⟨_,e,h,t,_⟩ := c.counts
  simp only [admitted, ite_eq_right (by omega : ¬N+1<145),entry,Rank.Valid,Rank.Band]
  omega

theorem core_chain (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 429 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ b : Piece (edges A vs), ∃ i r xs, Core g N b i ∧ Chain b r xs := by
  obtain ⟨_,_,b,_,i,c⟩ := single_core g len hn high
  obtain ⟨r,xs,ch⟩ := c.chain len high
  exact ⟨b,i,r,xs,c,ch⟩

#print axioms Core.entries
#print axioms core_chain
end Lollipop.Assembly
