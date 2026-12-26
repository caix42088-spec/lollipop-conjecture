import HalfTail
import CoreShape
import Stability
import BaseCases
/- Narrowing the residual task to short blocks. No shape premise is
   used in the unbounded reduction. -/
namespace Lollipop.Assembly
open Network Local Graph Blocks Forest Rank.SmallOrder Graph.PathHit.Correction
set_option maxHeartbeats 2200000

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V} {g : Census.Valid A vs}
  {b : Piece (edges A vs)} {i : V} {N : Nat}

def Short (g : Census.Valid A vs) (N : Nat) (b : Piece (edges A vs)) (i : V) : Prop :=
  Selected g N b i ∧ width b < 144 ∧ N < 286 ∧ (144 ≤ N → (N:Rat) < 3*width b)

theorem split_cases (g : Census.Valid A vs) (len : vs.length=N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ bs : List (Piece (edges A vs)), Covers bs ∧ ∃ b ∈ bs, ∃ i, Core g N b i ∨ Short g N b i := by
  obtain ⟨bs,w,b,hb,i,h⟩ := core_or_small g len hn high
  refine ⟨bs,w,b,hb,i,?_⟩
  rcases h with c|⟨_,small,s⟩
  · exact .inl c
  refine .inr ⟨s,small,?_,?_⟩
  · by_cases big : 286 ≤ N
    · have f := s.half_excluded big high
      rw [width_count s.atom] at f small
      have k : hNat b < 144 := Rat.natCast_lt_natCast.mp small
      have t : N < 2*hNat b := Rat.natCast_lt_natCast.mp (by grind)
      omega
    omega
  intro lg
  have x := above_target (by omega : 145 ≤ N+1) high
  rw [Rat.natCast_add] at x
  exact s.tail_excluded lg (by grind)

theorem wide_core (g : Census.Valid A vs) (len : vs.length=N+1) (hn : 286 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ b : Piece (edges A vs), ∃ i, Core g N b i := by
  obtain ⟨_,_,b,_,i,h⟩ := split_cases g len (by omega) high
  rcases h with c|⟨_,_,bad,_⟩
  · exact ⟨b,i,c⟩
  omega

theorem Core.complete_model (c : Core g N b i) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (zero : missing b = 0) : Census.IsModel A vs vs.length b.ports.length false := by
  obtain ⟨r,xs,ch⟩ := c.chain len high
  have := c.counts.1
  exact clique_chain g ch (by omega) (zero_missing g b zero)

#print axioms wide_core
#print axioms Core.complete_model
end Lollipop.Assembly

namespace Lollipop.Census
open Assembly Graph Network Rank.SmallOrder Graph.PathHit.Correction

def InFamilies {V : Type} (A : V → V → Bool) (xs : List V) (n : Nat) : Prop :=
  ∃ i, admitted n i ∧ Shape A xs n i

/-- The outstanding bounded tasks. The second is needed only for graphs
    with a short representative and a score at least that of the actual
    best admitted deleted graph. -/
def LowOrders : Prop := ∀ n, 9 ≤ n → n ≤ 25 → Localization n

def ShortBlocks : Prop :=
  ∀ {N : Nat}, 25 ≤ N → N < 286 →
    ∀ {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V} (g : Valid A vs),
    vs.length=N+1 → Rank.Near.threshold (N+1) ≤ HT g →
    ∀ (bs : List (Piece (edges A vs))), Assembly.Covers bs →
    ∀ b ∈ bs, ∀ i, Short g N b i → InFamilies A vs (N+1)

end Lollipop.Census
