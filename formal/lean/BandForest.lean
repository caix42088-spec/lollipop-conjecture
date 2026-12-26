import MediumForest
namespace Lollipop.Assembly
open Network Local Graph Forest
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool} {N : Nat}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V}
theorem band_forest (s : Selected g N b i) (len : vs.length=N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (lo : 2*width b ≥ (N:Rat)) (hi : 3*width b+1 ≤ 2*(N:Rat))
    (f : missing b=0 ∨ missing b=1) (eq : ((edges A vs).length:Rat)-N-rank b=0)
    (gap : 1000*(2*((N:Rat)+rank b)*(S N (N-hNat b:Nat)+Ksum g.con b+
        ((N:Rat)-width b)*Dsum g.con b i)-Budget.T N (N-hNat b)-
        deduction (width b) ((N:Rat)-width b) (delta b)-Rank.Near.threshold (N+1)) ≤ 200*(N:Rat)^3) :
    Census.InFamilies A vs (N+1) := by
  have single : Single vs b := by
    refine ⟨g.nd,g.full,?_⟩
    rw [len]
    grind
  obtain ⟨bs,a⟩ := Medium.bill s len hn high lo f single gap
  have pn := Rat.natCast_le_natCast.mpr hn
  unfold width at lo hi
  exact Medium.families g len high single
    (Rat.natCast_le_natCast.mp (by grind)) (Rat.natCast_le_natCast.mp (by grind))
    (Rat.natCast_le_natCast.mp (by grind)) (Rat.natCast_le_natCast.mp (by grind)) f a

#print axioms band_forest
end Lollipop.Assembly

