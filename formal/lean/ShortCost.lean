import AssemblyReduction
namespace Lollipop.Assembly
open Local
set_option maxHeartbeats 5000000

private theorem long_cost {N j : Nat} {m K D δ z : Rat}
    (hn : 9 ≤ N) (hj : 7 ≤ j) (fit : j ≤ N) (dense : 3*(N:Rat) ≤ 2*m)
    (nine : N=9 → z ≤ 1) (sp : z ≤ 2)
    (hk : 12*K ≤ (j:Rat)*(j+1)*(j+2))
    (hd : 6*D ≤ (j:Rat)*(j+2)) (dd : 2 ≤ δ) :
    (if N=9 then (245:Rat) else if N=10 then 260 else 250)*m*N*z ≤
      100*(2*m*surplus N j K D-Budget.T N j+deduction j ((N:Rat)-j) δ) := by
  have lg : 9 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr hn
  have big : 7 ≤ (j:Rat) := Rat.natCast_le_natCast.mpr hj
  have le := Rat.natCast_le_natCast.mpr fit
  have half := Reduction.half_budget (show 2 ≤ (j:Rat) by grind)
    (show 0 ≤ (N:Rat)-j by grind) hk hd (sixS N j)
  have lo : 28*(N:Rat)-112 ≤ S N j := by
    have h := sixS N j
    have p := Rat.mul_nonneg (show 0 ≤ (j:Rat) by grind)
      (show 0 ≤ 3*(N:Rat)-2*j-14+7 by grind)
    have t := Rat.mul_nonneg (show 0 ≤ (j:Rat)-7 by grind)
      (show 0 ≤ 3*(N:Rat)*j-2*(j:Rat)^2-14*j+24*N-96 by grind)
    grind
  have h := T_cap N j fit
  have u := Rat.mul_le_mul_of_nonneg_left half (show 0 ≤ m by grind)
  have v := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ m-N by grind)
  have nn : 0 ≤ deduction j ((N:Rat)-j) δ := by
    have t := Rat.mul_nonneg (show 0 ≤ (N:Rat)-j by grind) (show 0 ≤ (j:Rat) by grind)
    have r := Rat.mul_nonneg (show 0 ≤ (j:Rat)+1 by grind) (show 0 ≤ (j:Rat) by grind)
    apply Rat.mul_nonneg (by grind)
    unfold choose; grind
  have p := Rat.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ (N:Rat) by grind)
  have q := Rat.mul_le_mul_of_nonneg_left sp p
  have r := Rat.mul_le_mul_of_nonneg_left dense (show 0 ≤ (N:Rat) by grind)
  unfold surplus
  by_cases h9 : N=9
  · have x := Rat.mul_le_mul_of_nonneg_left (nine h9) p
    subst N
    simp only [↓reduceIte] at *
    grind
  have el : 10 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr (by omega : 10 ≤ N)
  have w := Rat.mul_le_mul_of_nonneg_left el (show 0 ≤ m by grind)
  have a := Rat.mul_nonneg (show 0 ≤ (N:Rat)-10 by grind) (show 0 ≤ m-N by grind)
  rw [ite_eq_right h9]
  split <;> grind


theorem short_cost (N j : Nat) {m K D δ z : Rat}
    (hn : 9 ≤ N) (hj : 2 ≤ j) (fit : j ≤ N) (dense : 3*(N:Rat) ≤ 2*m)
    (rules : 11 ≤ N ∨ (N=9 ∧ z≤1 ∧ 15≤m) ∨ (N=10 ∧ 20≤m) ∨ (N=10 ∧ z≤1 ∧ 17≤m))
    (cap : z ≤ choose j) (sp : z ≤ 2)
    (hk : 12*K ≤ (j:Rat)*(j+1)*(j+2))
    (hd : 6*D ≤ (j:Rat)*(j+2)) (dd : 2 ≤ δ) :
    (if N=9 then (245:Rat) else if N=10 then 260 else 250)*m*N*z ≤
      100*(2*m*surplus N j K D-Budget.T N j+deduction j ((N:Rat)-j) δ) := by
  by_cases large : 7 ≤ j
  · exact long_cost hn large fit dense (by grind) sp hk hd dd
  have lg : 9 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr hn
  have big : 2 ≤ (j:Rat) := Rat.natCast_le_natCast.mpr hj
  have le := Rat.natCast_le_natCast.mpr fit
  have pm : 0 ≤ m := by grind
  have pn : 0 ≤ (N:Rat) := by grind
  have p := Rat.mul_nonneg pm pn
  have q := Rat.mul_le_mul_of_nonneg_left sp p
  have r := Rat.mul_le_mul_of_nonneg_left cap p
  have t := Budget.q_le N j fit
  have y := sixS N j
  have z₁ := Rat.mul_le_mul_of_nonneg_left hk pm
  have z₂ := Rat.mul_le_mul_of_nonneg_left hd (Rat.mul_nonneg pm (show 0 ≤ (N:Rat)-j by grind))
  have z₃ := congrArg (fun x : Rat => m*x) y
  have dc : 0 ≤ choose ((j:Rat)+1)+((N:Rat)-j)*j := by
    have v := Rat.mul_nonneg (show 0 ≤ (N:Rat)-j by grind) (show 0 ≤ (j:Rat) by grind)
    have w := Rat.mul_nonneg (show 0 ≤ (j:Rat)+1 by grind) (show 0 ≤ (j:Rat) by grind)
    unfold choose; grind
  have z₄ := Rat.mul_le_mul_of_nonneg_right dd dc
  unfold surplus deduction
  unfold choose at r z₄ ⊢
  unfold Q6 at t
  have cases : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases rules with ord|⟨rfl,s,_⟩|⟨rfl,_⟩|⟨rfl,s,_⟩
  · have e : 11 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr ord
    have u := Rat.mul_nonneg (show 0 ≤ (N:Rat)-11 by grind) (show 0 ≤ 2*m-3*N by grind)
    have v := Rat.mul_nonneg (show 0 ≤ (N:Rat)-11 by grind) (show 0 ≤ (N:Rat)-11 by grind)
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> grind
  · have := Rat.mul_le_mul_of_nonneg_left s p
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> grind
  · rcases cases with rfl|rfl|rfl|rfl|rfl <;> grind
  · have := Rat.mul_le_mul_of_nonneg_left s p
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> grind

#print axioms short_cost


end Lollipop.Assembly

