import Through38
import TinyReduce
import TinyForest
import PreciseActual
namespace Lollipop.Census
open Assembly Graph Graph.PathHit.Correction Rank.SmallOrder Network
set_option maxHeartbeats 2200000
variable {n N : Nat}

theorem reduced {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    (g : Valid A vs) (len : vs.length=N+1) (hn : 9 ≤ N) (up : N≤36)
    (high : Rank.Near.threshold (N+1) ≤ HT g) :
    InFamilies A vs (N+1) ∨
    (N≤31 ∧ ∃ b : Piece (edges A vs), ∃ i, ∃ f : Nat,
     Precise g N b i ∧ 4≤hNat b ∧ 2≤f ∧ missing b=(f:Rat) ∧
       PreciseGrid.hard N (hNat b) f=true) := by
  obtain ⟨D,par,order,path,bs,a,tr,cov,full,_,_,_,b,hb,i,p⟩ := short_precise g len (by omega) high
  obtain ⟨f,hf,l⟩ := PreciseGrid.range_control p (by omega) up high
  rcases PreciseGrid.split_live l with ⟨sm,_⟩|⟨z,j,k,t⟩
  · have one : missing b ≤ 1 := by rw [hf];exact Rat.natCast_le_natCast.mpr sm
    obtain ⟨ok,eq⟩ := tiny_no_extra g hn up high tr cov hb par full order path p.selected one
    exact .inl (tiny_forest g len (by omega) up high par p.selected one eq ok)
  exact .inr ⟨z,b,i,f,p,j,k,hf,t⟩

theorem localization33 (hn : 33 ≤ n) : Localization n := by
  classical
  by_cases lg : 38 ≤ n
  · exact localization38 lg
  cases n with
  | zero => omega
  | succ N =>
    intro g len high
    exact (reduced g len (by omega) (by omega) high).resolve_right (by intro h;have := h.1;omega)

theorem order33 (hn : 33 ≤ n) : Claims n :=
  from_localization (by omega) (localization33 hn)

#print axioms reduced
#print axioms localization33
#print axioms order33
end Lollipop.Census
