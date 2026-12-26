import DropGraph
namespace Lollipop.RecSpec.Drop
open Network Assembly Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E F : List (Edge V)} {b : Piece E} {v r : V}

omit [DecidableEq V] in
theorem polar (c : Connected E) (x y j : V) :
    2*voltage c x j y = resistance c x j + resistance c y j - resistance c x y := by
  have a := transfer c x j x y
  have l := transfer c y j y x
  have k := transfer c x j y j
  have u := opposite (voltage_current c x y)
  have eq := congrFun (unitCurrent_unique c u (voltage_current c y x)
    (by unfold reversed; grind) (voltage_zero c y x)) j
  unfold reversed at eq
  rw [voltage_zero c x j,voltage_zero c y j] at k
  have e := resistance_symm c x y
  unfold resistance at *
  grind

omit [DecidableEq V] in
theorem dual (E : List (Edge V)) (p q : V → Rat) (d : Rat) :
    2*d*total E (test p q) ≤ d*d*total E (test q q) + total E (test p p) := by
  rw [← total_scalar,← total_scalar,← total_add]
  apply sum_le_on
  intro e _
  have := square (d*(q e.1-q e.2)-(p e.1-p e.2))
  unfold test
  grind

omit [DecidableEq V] in
theorem average (c : Connected E) (xs : List V) (j : V) (q : V → Rat)
    {d : Rat} (ld : (xs.length:Rat)=d) :
    2*d*total xs (fun i => q i-q j) ≤ d*d*total E (test q q) +
      d*total xs (fun i => resistance c i j) -
      (1/2:Rat)*total xs (fun i => total xs (resistance c i)) := by
  let p x := total xs (fun i => voltage c i j x)
  have eq (f : V → Rat) : total E (test p f) = total xs (fun i => f i-f j) := by
    have b : total E (test p f) = total E (fun e => total xs (fun i => test (voltage c i j) f e)) := by
      apply sum_congr
      intro e _
      rw [show test p f e = (f e.1-f e.2)*(p e.1-p e.2) by unfold test;grind]
      unfold p
      rw [← sum_sub,← total_scalar]
      apply sum_congr
      intro i _
      unfold test
      grind
    rw [b,sum_swap E xs (fun e i => test (voltage c i j) f e)]
    exact sum_congr _ (fun i _ => voltage_current c i j f)
  have value : total E (test p p) = d*total xs (fun i => resistance c i j) -
      (1/2:Rat)*total xs (fun i => total xs (resistance c i)) := by
    have pj : p j=0 := by unfold p;simp only [voltage_zero,sum_zero]
    rw [eq,pj]
    simp only [show ∀ z : Rat, z-0=z by intro z;grind]
    let s := total xs (fun i => resistance c i j)
    have pi (i : V) : 2*p i = s + d*resistance c i j - total xs (resistance c i) := by
      unfold p s
      rw [← total_scalar,← ld,← sum_constant,← total_add,← sum_sub]
      apply sum_congr
      intro u _
      rw [polar,resistance_symm c u i]
    have l := sum_congr xs (fun i _ => pi i)
    rw [total_scalar xs _ p,sum_sub xs (fun i => s+d*resistance c i j)
      (fun i => total xs (resistance c i)),total_add xs (fun _ => s) (fun i => d*resistance c i j),
      sum_constant,ld,total_scalar xs d (fun i => resistance c i j)] at l
    unfold s at l
    grind
  have u := dual E p q d
  rw [eq,value] at u
  grind

omit [DecidableEq V] in
theorem star_dual (xs : List V) (φ : V → Rat) (v j : V)
    {d : Rat} (ld : (xs.length:Rat)=d) :
    2*d*d*(φ v-φ j) - 2*d*total xs (fun i => φ i-φ j) ≤
    d*d*total xs (fun i => (φ v-φ i)^2) + d := by
  have b : total xs (fun _ => 2*d*(φ v-φ j)) - 2*d*total xs (fun i => φ i-φ j) ≤
      d*d*total xs (fun i => (φ v-φ i)^2) + total xs (fun _ => 1) := by
    rw [← total_scalar,← total_scalar,← sum_sub,← total_add]
    apply sum_le_on
    intro i _
    have := square (d*(φ v-φ i)-1)
    grind
  rw [sum_constant,sum_constant,ld] at b
  grind

end Lollipop.RecSpec.Drop
