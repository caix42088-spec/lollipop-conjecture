import Bounded
import RankOrdinary
import RankRareCount

namespace Lollipop.Census
open Assembly Graph Graph.PathHit.Correction Rank.SmallOrder Network
set_option maxHeartbeats 2200000
variable {V : Type} {A : V → V → Bool} {vs : List V} {n N : Nat}

theorem resolve_core [DecidableEq V] (g : Valid A vs) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ HT g) {b : Piece (edges A vs)} {i : V}
    (c : Core g N b i) : InFamilies A vs (N+1) := by
  rcases c.2.2.2.2.1 with z|d
  · have m := c.complete_model len high z
    rw [len] at m
    exact ⟨.L b.ports.length,c.entries.1,m⟩
  · have m := c.deleted_model len high d
    rw [len] at m
    exact ⟨.D b.ports.length,c.entries.2,m⟩

theorem unbounded_localization (hn : 287 ≤ n) : Localization n := by
  classical
  cases n with
  | zero => omega
  | succ N =>
    intro W B xs g len high
    obtain ⟨b,i,c⟩ := wide_core g len (by omega) high
    exact resolve_core g len high c

/-- Unconditional result at all orders from 287 on. The graph may use
    any vertex type. No enumeration, decomposition or score certificate
    has to be supplied as a hypothesis. -/
theorem unbounded (hn : 287 ≤ n) : Claims n :=
  from_localization (by omega) (unbounded_localization hn)

theorem large_maximum (hn : 287 ≤ n) (g : Valid A vs) (len : vs.length=n) :
    HT g ≤ actual n (.L (winner n)) ∧
    (HT g = actual n (.L (winner n)) ↔ IsModel A vs n (winner n) false) :=
  max_unique (unbounded hn) g len

theorem stability (hn : 287 ≤ n) (g : Valid A vs) (len : vs.length=n)
    (near : 8*(actual n (.L (winner n))-HT g) ≤ (n:Rat)^3) : IsL A vs n :=
  stable_of_claims hn (unbounded hn) g len near

/-- A single unconditional statement of both results on the proved domain. -/
theorem proved_orders (hn : 6 ≤ n) (domain : n ≤ 8 ∨ 287 ≤ n) : Claims n := by
  rcases domain with small|big
  · exact base_cases hn small
  · exact unbounded big

/-- Logical boundary of the uniform theorem. These are actual propositions
    to be proved separately. Neither is added to the environment as a fact. -/
theorem from_bounded_tasks (lo : LowOrders) (mid : ShortBlocks)
    (hn : 6 ≤ n) : Claims n := by
  classical
  by_cases d : n ≤ 8 ∨ 287 ≤ n
  · exact proved_orders hn d
  by_cases small : n ≤ 25
  · exact from_localization hn (lo n (by omega) small)
  apply from_localization hn
  cases n with
  | zero => omega
  | succ N =>
    intro W B xs g len high
    obtain ⟨bs,cv,b,hb,i,c⟩ := split_cases g len (by omega) high
    rcases c with a|a
    · exact resolve_core g len high a
    · exact mid (by omega) (by omega) g len high bs cv b hb i a

#print axioms unbounded_localization
#print axioms unbounded
#print axioms large_maximum
#print axioms stability
#print axioms proved_orders
#print axioms from_bounded_tasks
end Lollipop.Census
