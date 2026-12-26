import RankGraphScore
import Exterior

namespace Lollipop.Graph.PathHit.Correction
open Rank.SmallOrder
set_option maxHeartbeats 1700000

def rounded (n : Nat) : Nat := (28*n+25)/50

/-- Even for t = p the polynomial part of 6W exceeds the bridge-only
    polynomial of the ordinary lollipop once p ≥ 26. -/
private theorem spare {p t : Rat} (hp : 26 ≤ p) (ht : 0 ≤ t) (hu : t ≤ p) :
    0 ≤ 3*p*(p-1)^2+6*t*(p-1)^2+6*t*(p+1)+12
        -2*t*(t+1)*(3*p+t-1)+6*p*t := by
  have pn : 0 ≤ p := by grind
  have q := Exterior.square p
  have a := Rat.mul_nonneg q (show 0 ≤ p-26 by grind)
  have b := Rat.mul_nonneg (show 0 ≤ p-t by grind) (show 0 ≤ 2*p^2+20*p by grind)
  have c := Rat.mul_nonneg (show 0 ≤ p-t by grind) (show 0 ≤ 4*p+t by grind)
  have d := Rat.mul_nonneg ht (show 0 ≤ (p-t)*(4*p+t)+p+1 by grind)
  have e := Rat.mul_nonneg ht pn
  grind

theorem deleted_bridge {n p : Nat} (hp : 26 ≤ p) (hn : p ≤ n) (hu : n ≤ 2*p) :
    Exterior.score6 n p ≤ 6*Rank.value n (.D p) := by
  have a := le_cast hp
  have b := le_cast hn
  have c := le_cast hu
  have v := spare (p:=(p:Rat)) (t:=(n:Rat)-p) (by grind) (by grind) (by grind)
  have h : Exterior.score6 n p ≤ ((Rank.deleted n p:Int):Rat) := by
    unfold Exterior.score6 Rank.deleted shifted sum6
    dsimp only
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,
      Rat.intCast_ofNat,Rat.intCast_natCast]
    grind
  have s := scaled_rank (n:=n) (x:=.D p) (show 0 < (p:Int)-2 by omega)
  simp only [Rank.score,Rank.Score.num,Rank.W,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] at s
  apply Rat.le_of_mul_le_mul_left _ (show 0 < (p:Rat)-2 by grind)
  have t := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ (p:Rat)-2 by grind)
  grind

theorem rounded_admitted (n : Nat) (hn : 145 ≤ n) : admitted n (.D (rounded n)) := by
  simp only [admitted,ite_eq_right (by omega : ¬n<145),entry,Rank.Valid,Rank.Band]
  unfold rounded
  omega

theorem rounded_target (n : Nat) (hn : 145 ≤ n) :
    Exterior.F n < 6250*actual n (.D (rounded n)) := by
  let p := rounded n
  have hl : 28*n ≤ 50*p+25 := by unfold p rounded; omega
  have hu : 50*p ≤ 28*n+25 := by unfold p rounded; omega
  have ht : p < n := by omega
  have hp : 26 ≤ p := by omega
  have na := le_cast hn
  have la := le_cast hl
  have ua := le_cast hu
  have e := Exterior.rounded_target (n:=(n:Rat)) (p:=p) (by grind) (by grind) (by grind)
  have f := deleted_bridge (n:=n) hp (by omega) (by omega)
  have l : Rank.value n (.D p) ≤ actual n (.D p) := by
    rw [actual,dite_eq_left (by omega : 4 ≤ p)]
    exact lower_D (by omega) (by omega) _
  change Exterior.F n < 6250*actual n (.D p)
  grind

theorem outside_target (n : Nat) (hn : 145 ≤ n) :
    Exterior.F n < 6250*actual n (.D (outside n (K n))) := by
  have v := rounded_target n hn
  by_cases eq : rounded n = outside n (K n)
  · rwa [eq] at v
  have f := (actual_ranking n (by omega)).2.2.2.2.2 (rounded n) (rounded_admitted n hn) eq
  grind

#print axioms deleted_bridge
#print axioms rounded_target
#print axioms outside_target
end Lollipop.Graph.PathHit.Correction
