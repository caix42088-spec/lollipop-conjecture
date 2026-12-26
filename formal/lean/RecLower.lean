import RecRow
import RecSpectrum
namespace Lollipop.RecSpec
open Network Assembly Local Endpoints
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {E : List (Edge V)}
  {J : Piece E} {i j : V} {W R : List V} {K D M h d : Rat}

theorem resistance_lower (con : Connected E) (simple : Simple E)
    (hi : i ∈ J.ports) (hj : j ∈ J.ports) (ne : i ≠ j) :
    2 ≤ (J.ports.length:Rat)*resistance con i j := by
  have f := complete_lower con simple J hi hj ne
  have z := Rat.natCast_le_natCast.mpr (distinct_two hi hj ne)
  have p : 0 < width J+1 := by unfold width;grind
  have r := Rat.mul_le_mul_of_nonneg_right f (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (by grind)] at r
  unfold width at r;grind

theorem rowK_simple (con : Connected E) (simple : Simple E)
    (perm : J.ports.Perm (W++R))
    (len : (J.ports.length:Rat)=h) (sz : (W.length:Rat)=d)
    (pos : 0 < h) (bound : Limits con J K D M) :
    2*h*total W (Dsum con J) ≤ 2*h*K+h*d*(d-1)*M-2*(h-d)*(h-d-1) := by
  apply rowK con perm len sz pos bound
  intro i hi j hj ne
  rw [← len]
  exact resistance_lower con simple hi hj ne

#print axioms rowK_simple
end Lollipop.RecSpec

