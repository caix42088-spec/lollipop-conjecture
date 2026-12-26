import MidTest
import RankNearApply
import AssemblyReduction

/-! Exact sixfold scaling for the finite localization checks. -/
namespace Lollipop.Medium
open Rank.SmallOrder Graph.PathHit Graph.PathHit.Correction
set_option maxHeartbeats 1800000
variable {N h : Nat}

theorem path_eq (fit : h ≤ N) : (S N h:Rat) = 6*Assembly.S N h := by
  have := Rat.natCast_le_natCast.mpr fit
  rw [Assembly.sixS]
  unfold S
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.intCast_ofNat]
  grind

private theorem half (hj : 2*h ≤ N+1) : (Q N h:Rat) = 6*Budget.T N h := by
  rw [Budget.q_eq N h hj]
  unfold Q Local.Q6
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.intCast_ofNat, Rat.intCast_neg, Rat.intCast_pow]

theorem tax_eq (fit : h ≤ N) : (T N h:Rat) = 6*Budget.T N h := by
  unfold T
  split
  · exact half (by omega)
  · rw [Rat.intCast_sub,Rat.intCast_add,half (by omega),half (by omega),half (by omega)]
    have s₁ := Budget.symmetric (N/2) (N-N/2)
    have s₂ := Budget.symmetric h (N-h)
    rw [show N/2+(N-N/2)=N by omega] at s₁
    rw [show h+(N-h)=N by omega] at s₂
    grind

theorem cutoff_le (hn : 144 ≤ N) : (cutoff N:Rat) ≤ 6*Rank.Near.threshold (N+1) := by
  let n := N+1
  let p := Census.deleted n
  have hn' : 145 ≤ n := by unfold n; omega
  have ok : admitted n (.D p) := (actual_ranking n (by omega)).2.2.1
  simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Rank.Valid,Rank.Band] at ok
  have hp : 4 ≤ p := by omega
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
#print axioms path_eq
#print axioms tax_eq
end Lollipop.Medium