import MidActual
import Lower
import ShortPrecise
import MediumForest
import Unbounded

namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2500000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V} {N : Nat}

theorem mid_range (g : Census.Valid A vs) (len : vs.length=N+1) (hn : 98 ≤ N)
    (up : N<286) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    Census.InFamilies A vs (N+1) := by
  have dense := dense_contender g len (by omega) high
  have nn : 10 ≤ N := by omega
  have par := Budget.parameters g.nd g.full len nn dense
  obtain ⟨bs,a,tr,cov,full,_,_,b,hb,i,s⟩ := full_reduction g len nn dense
  have n := Rat.natCast_le_natCast.mpr hn
  by_cases big : 144 ≤ width b
  · obtain ⟨lo,hi,f,_,_⟩ := s.large_control big high
    exact Census.resolve_core g len high
      (show Core g N b i from ⟨s,big,lo,hi,f.imp And.left And.left,
        no_surplus g len nn dense tr cov full hb s big high⟩)
  have e (lg : 144 ≤ N) : (N:Rat) < 3*width b := by
    have w := above_target (by omega : 145 ≤ N+1) high
    rw [Rat.natCast_add] at w
    exact s.tail_excluded lg (by grind)
  obtain ⟨lo,hi,f,sp,gap⟩ := Lollipop.Lower.range_control s hn up (by grind) e high
  obtain ⟨cyc,gain⟩ := lower_gain s len hn lo hi f
  have eq : ((edges A vs).length:Rat)-N-rank b=0 := by
    apply Classical.byContradiction
    intro bad
    have := s.total
    have pos : 0 < ((edges A vs).length:Rat)-N-rank b := by grind
    have tax := lower_penalty g tr cov hb par full rfl (fun j => P_exact N j _) s n cyc (by grind) pos
    have pay := Rat.mul_le_mul_of_nonneg_left gain (Rat.le_of_lt pos)
    have q := Rat.pow_pos (n:=3) (show 0 < (N:Rat) by grind)
    have r := Rat.mul_pos pos q
    grind
  exact medium_forest s len (by omega) high (by grind) (by grind) f eq gap

end Lollipop.Assembly

namespace Lollipop.Census
open Assembly Graph Graph.PathHit.Correction Rank.SmallOrder
set_option maxHeartbeats 1800000
variable {n : Nat}

theorem localization99 (hn : 99 ≤ n) : Localization n := by
  classical
  by_cases lg : 287 ≤ n
  · exact unbounded_localization lg
  cases n with
  | zero => omega
  | succ N =>
    intro g len high
    exact mid_range g len (by omega) (by omega) high

theorem order99 (hn : 99 ≤ n) : Claims n :=
  from_localization (by omega) (localization99 hn)

#print axioms mid_range
#print axioms localization99
#print axioms order99
end Lollipop.Census
