/-
  Exact bridge from the directed model score to the integer score functions
  used in the ranking proofs. The direction conditions are applied later.
-/
import PathHitCore
import RankBridge
namespace Lollipop.Graph.PathHit
open Local
set_option maxHeartbeats 3500000

theorem scale_pos {p : Nat} {del : Bool} (hp : 2 ≤ p) (hd : del = true → 4 ≤ p) :
    0 < scale p del := by
  apply Rat.mul_pos (Rat.natCast_pos.mpr (by omega : 0 < p))
  unfold factor
  split
  next h =>
    have := le_cast (hd h)
    grind
  · decide

theorem scaled_rank {n : Int} {x : Rank.Candidate} (pos : 0 < (Rank.score n x).den) :
    ((Rank.score n x).den : Rat) * (6 * Rank.value n x) = ((Rank.score n x).num : Rat) := by
  have h := Rat.intCast_pos.mpr pos
  have nz : ((Rank.score n x).den : Rat) ≠ 0 := by grind
  unfold Rank.value
  rw [Rat.mul_comm 6, Rat.div_mul_cancel (by decide : (6:Rat) ≠ 0),
    Rat.mul_comm, Rat.div_mul_cancel nz]

theorem cancel_scale {c a b : Rat} (hc : 0 < c) (h : c*a = c*b) : a = b := by
  have hz : c*(a-b) = 0 := by grind
  have := (Rat.mul_eq_zero.mp hz).resolve_left (by grind)
  grind

theorem outward_L {n p : Nat} (hp : 2 ≤ p) (hn : p ≤ n) :
    outward n p false = Rank.value n (.L p) := by
  have z := scaled_rank (n := n) (x := .L p)
    (show 0 < (p : Int) by omega)
  unfold Rank.score Rank.Z Rank.Score.num shifted at z
  simp only [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
    Rat.intCast_pow,Rat.intCast_neg,Rat.intCast_ofNat] at z
  apply cancel_scale (c := 6) (by decide)
  apply cancel_scale (scale_pos (del := false) hp (by simp))
  rw [outward_scaled hp hn (by simp)]
  unfold UZ RZ ZR UR RU UU scale factor mass coreMass tail defect bridge6
  simp only [Bool.false_eq_true,↓reduceIte]
  grind

theorem outward_D {n p : Nat} (hp : 4 ≤ p) (hn : p ≤ n) :
    outward n p true = Rank.value n (.D p) := by
  have z := scaled_rank (n := n) (x := .D p)
    (show 0 < (p : Int)-2 by omega)
  unfold Rank.score Rank.W Rank.Score.num Rank.deleted shifted sum6 at z
  simp only [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
    Rat.intCast_pow,Rat.intCast_ofNat] at z
  have h := congrArg (fun a : Rat => (p : Rat) * a) z
  apply cancel_scale (c := 6) (by decide)
  apply cancel_scale (scale_pos (del := true) (show 2 ≤ p by omega) (fun _ => hp))
  rw [outward_scaled (by omega) hn (fun _ => hp)]
  unfold UZ RZ ZR UR RU UU scale factor mass coreMass tail defect bridge6
  simp only [↓reduceIte]
  grind

theorem lower_L {n p : Nat} (hp : 2 ≤ p) (hn : p ≤ n)
    (g : Census.Valid (model n p false) (List.finRange n)) :
    Rank.value n (.L p) ≤ Census.HT g := by
  rw [HT_formula hp hn (by simp) g, ← outward_L hp hn]
  exact outward_le _ _ _

theorem lower_D {n p : Nat} (hp : 4 ≤ p) (hn : p ≤ n)
    (g : Census.Valid (model n p true) (List.finRange n)) :
    Rank.value n (.D p) ≤ Census.HT g := by
  rw [HT_formula (by omega) hn (fun _ => hp) g, ← outward_D hp hn]
  exact outward_le _ _ _

#print axioms lower_L
#print axioms lower_D
end Lollipop.Graph.PathHit

