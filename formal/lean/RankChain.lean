import RankBranch
import AssemblyJoin

namespace Lollipop.Assembly.Forest
open Network Local Blocks Graph
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {g : Census.Valid A vs} {N : Nat} {b : Piece (edges A vs)} {i : V}

/-- At the actual candidate threshold, once all cycle rank is in the
    selected large block, its exterior must be a single unbranched chain. -/
theorem large_bill (s : Selected g N b i) (len : vs.length=N+1)
    (big : 144 ≤ width b) (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (single : Single vs b) : ∃ bs, Merged g.con vs (outwardP N (edges A vs).length) b
      (reserve (edges A vs).length (outside vs b)) bs [] := by
  obtain ⟨lo,hi,f,_,_⟩ := s.large_control big high
  have p : 240 ≤ (N:Rat) := by grind
  have hn : 10 ≤ N := Rat.natCast_le_natCast.mp (by grind)
  have many : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat) := by
    have k := s.total
    have fm : missing b=0 ∨ missing b=1 := f.imp And.left And.left
    have q := Rat.mul_nonneg (show 0 ≤ width b by grind) (show 0 ≤ width b-144 by grind)
    unfold missing choose at fm
    grind
  have par := Budget.parameters g.nd g.full len hn many
  obtain ⟨bs,ms,a⟩ := merged g.con (simple_edges g) par single s.atom (large_schedule s len lo)
  have eq := large_tight s len big high single a
  subst ms
  exact ⟨bs,a⟩

theorem large_chain (s : Selected g N b i) (len : vs.length=N+1)
    (big : 144 ≤ width b) (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (single : Single vs b) : ∃ r xs, Chain b r xs := by
  obtain ⟨_,a⟩ := large_bill s len big high single
  exact a.tight rfl

#print axioms large_bill

#print axioms large_chain
end Lollipop.Assembly.Forest
