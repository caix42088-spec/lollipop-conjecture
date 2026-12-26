import MidPath

namespace Lollipop.CompactRange
open Medium (cutoff)
open Rank.SmallOrder Graph.PathHit Graph.PathHit.Correction
set_option maxHeartbeats 1800000
variable {N : Nat}

theorem cutoff_le (hn : 37 ≤ N) (upper : N < 64) : (cutoff N:Rat) ≤ 6*Rank.Near.threshold (N+1) := by
  let n := N+1
  let p := Census.deleted n
  have hn' : 38 ≤ n := by unfold n; omega
  have ok : admitted n (.D p) := (actual_ranking n (by omega)).2.2.1
  have n₁ : n < 145 := by unfold n; omega
  simp only [admitted,ite_eq_left n₁,Rank.SmallOrder.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hp : 4 ≤ p := ok.1
  have hpn : p ≤ n := by omega
  have h : Rank.value n (.D p) ≤ actual n (.D p) := by
    rw [actual,dite_eq_left hp]
    exact lower_D hp hpn _
  have g := scaled_rank (n:=n) (x:=.D p) (show 0 < (p:Int)-2 by omega)
  simp only [Rank.score,Rank.Score.num,Rank.W,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] at g
  have d := Rat.natCast_le_natCast.mpr hp
  have v := Rat.natCast_le_natCast.mpr hpn
  have b : ((Rank.deleted n p:Int):Rat) ≤ 6*Rank.value n (.D p) := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < (p:Rat)-2 by grind)
    grind
  change ((Rank.deleted n p:Int):Rat) ≤ 6*actual n (.D p)
  grind

#print axioms cutoff_le
end Lollipop.CompactRange