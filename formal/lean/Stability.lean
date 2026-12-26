import Global
import RankGap
/- A concrete stability neighbourhood, obtained with rational
   inequalities only. The global structural premise is discharged in
   the large-order theorem. -/
namespace Lollipop.Census
open Rank.SmallOrder Rank.Gap Graph.PathHit.Correction
set_option maxHeartbeats 2000000

theorem coefficient_lower {x : Rat} (p : 0 ≤ x) (f : 0 ≤ 1+x-5*x^2) :
    17 ≤ 125 * coefficient x := by
  have h : 25*x ≤ 14 := by
    apply Classical.byContradiction
    intro a
    have := Rat.mul_nonneg (show 0 ≤ 25*x-14 by grind) (show 0 ≤ 25*x+9 by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ 14-25*x by grind)
    (show 0 ≤ 658+1175*x-1250*x^2 by
      have := Rat.mul_nonneg p (show 0 ≤ 14-25*x by grind);grind)
  unfold coefficient
  grind

theorem gap_eighth {n : Nat} (hn : 287 ≤ n) :
    (n:Rat)^3 < 8*(actual n (.L (winner n))-actual n (.D (deleted n))) := by
  have hr : 287 ≤ (n:Rat) := Rat.natCast_le_natCast.mpr hn
  obtain ⟨pos,lt,_,f,_⟩ := bracket n (by omega)
  have c := coefficient_lower pos f
  have a := Rat.mul_le_mul_of_nonneg_right c (Rat.pow_nonneg (n:=3) (Rat.natCast_nonneg (a:=n)))
  have b := Rat.mul_pos (Rat.pow_pos (n:=2) (show 0 < (n:Rat) by grind))
    (show 0 < 11*(n:Rat)-3000 by grind)
  have g := (gap_estimate n (by omega) (lower n) Rat.le_refl (Rat.le_of_lt lt)).1
  unfold gap at g
  rw [champion n (by omega)] at g
  unfold winner deleted
  grind

theorem stable_of_claims {n : Nat} (hn : 287 ≤ n) (h : Claims n)
    {V : Type} {A : V → V → Bool} {xs : List V} (g : Valid A xs) (len : xs.length=n)
    (near : 8*(actual n (.L (winner n))-HT g) ≤ (n:Rat)^3) :
    IsL A xs n := by
  apply Classical.byContradiction
  intro bad
  have := gap_eighth hn
  rcases (h.comparison g len).2 bad with ⟨_,e⟩|e <;> grind

#print axioms gap_eighth
#print axioms stable_of_claims
end Lollipop.Census
