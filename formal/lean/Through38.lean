import Through99
import ShorterActual
import CompactActual
import ShortBandEnd
namespace Lollipop.Census
open Assembly Graph Graph.PathHit.Correction Rank.SmallOrder
set_option maxHeartbeats 2200000
variable {n N : Nat}

theorem intermediate {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    (g : Valid A vs) (len : vs.length=N+1) (hn : 37 ≤ N)
    (up : N<98) (high : Rank.Near.threshold (N+1) ≤ HT g) :
    InFamilies A vs (N+1) := by
  obtain ⟨D,par,order,path,bs,a,tr,cov,full,_,_,b,hb,i,s⟩ := short_reduction g len (by omega) high
  have n := Rat.natCast_le_natCast.mpr hn
  have q := Rat.pow_nonneg (n:=3) (Rat.natCast_nonneg (a:=N))
  by_cases m : 64 ≤ N
  · obtain ⟨lo,hi,f,sp,gap⟩ := Shorter.range_control s m up high
    exact shortband_finish g len (by omega) high tr cov hb par full order path s
      (by grind) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨lo,hi,f,sp,gap⟩ := CompactRange.range_control s hn (by omega) high
  exact shortband_finish g len (by omega) high tr cov hb par full order path s
    (by grind) lo (by grind) (by grind) (by grind)

theorem localization38 (hn : 38 ≤ n) : Localization n := by
  classical
  by_cases lg : 99 ≤ n
  · exact localization99 lg
  cases n with
  | zero => omega
  | succ N =>
    intro g len high
    exact intermediate g len (by omega) (by omega) high

theorem order38 (hn : 38 ≤ n) : Claims n :=
  from_localization (by omega) (localization38 hn)

#print axioms intermediate
#print axioms localization38
#print axioms order38
end Lollipop.Census
