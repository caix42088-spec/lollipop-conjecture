import Comparison

/-! Strengthened comparisons in §5.1–5.2 of the second manuscript.
    C=h(h+1)/2, m=C+t, S=S_t. The common bridge polynomial is cancelled
    from the candidate lower bound and the block upper bound. -/
namespace Lollipop.Rank.Near
open Comparison
set_option maxHeartbeats 3000000

variable {h t C m S A M K D N u : Rat}

/-- The extra slack needed in the deletion problem, as opposed to the
    first-place comparison. -/
theorem tail_slack (a : Comparison.Near h t C m S) :
    15*m*t < 19*S ∧ 13*h^2 < S := by
  obtain ⟨hp,tp,_,_,_,_,_,_⟩ := prelim a
  obtain ⟨hh,ht,hu,hc,he,hs⟩ := a
  have hn := Rat.le_of_lt hp
  have x := Rat.mul_nonneg (show 0 ≤ 3*(t+1)-2*h by grind) (show 0 ≤ 3*h+2+t by grind)
  have y := Rat.mul_nonneg hn (show 0 ≤ 3*(3*h+2+t)-11*h by grind)
  have z := Rat.mul_pos hp (show 0 < 13*h-1215 by grind)
  have p := Rat.mul_lt_mul_of_pos_left
    (show 90*m < 19*(t+1)*(3*h+2+t) by grind) tp
  have q := Rat.mul_le_mul_of_nonneg_left (show 22*h^2 ≤ 9*(t+1)*(3*h+2+t) by grind)
    (Rat.le_of_lt tp)
  have v := Rat.mul_pos (Rat.pow_pos (n:=2) hp) (show 0 < 22*t-702 by grind)
  grind

theorem high_deficit (a : Comparison.Near h t C m S) (ha : 20 ≤ A) (hm : 0 ≤ m-A)
    (diam : 4*h*M ≤ 3*A) (hk : K ≤ h+A*M) (hd : D ≤ h*M) :
    2*(m-A)*(K+t*D) < 2*(A-1)*S+h*C+t*h^2 := by
  obtain ⟨hp,tp,_,_,mt,me,_,sp⟩ := prelim a
  have ms := (tail_slack a).1
  have ap : 0 < A := by grind
  have td := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt tp)
  have cap : K+t*D ≤ h+(A+t*h)*M := by grind
  have ca := Rat.mul_le_mul_of_nonneg_left cap hm
  have ma := Rat.mul_nonneg (Rat.le_of_lt ap) (show 0 ≤ t*h-m+A by grind)
  have eq : (m-A)*(A+t*h) ≤ m*t*h := by grind
  have left := Rat.mul_le_mul_of_nonneg_right diam
    (Rat.mul_nonneg hm (Rat.add_nonneg (Rat.le_of_lt ap)
        (Rat.le_of_lt (Rat.mul_pos tp hp))))
  have right := Rat.mul_le_mul_of_nonneg_left eq (Rat.le_of_lt ap)
  have both : 4*(m-A)*(A+t*h)*M ≤ 3*A*m*t := by
    apply Rat.le_of_mul_le_mul_left _ hp
    grind
  have slack := Rat.mul_lt_mul_of_pos_left ms ap
  have pos := Rat.mul_pos ap hp
  have margin := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt sp)
  grind

/-- Also used at A=1, where the two copies of 2S cancel later. -/
theorem small_deficit_budget (a : Comparison.Near h t C m S) (ha : 1 ≤ A) (ha' : A ≤ 19)
    (hm : 0 ≤ m-A) (hk : (h-A)*(K-h) ≤ 2*A) (hd : (h-A)*D ≤ 2*h) :
    2*(m-A)*(K+t*D)-(h-A)*(C+t*h)-(h*C+t*h^2) < 13*A*h^2 := by
  obtain ⟨hp,tp,_,_,_,_,_,_⟩ := prelim a
  obtain ⟨hh,_,up,hc,he,_⟩ := a
  have tn := Rat.le_of_lt tp
  have hn := Rat.le_of_lt hp
  have ap : 0 < A := by grind
  have an := Rat.le_of_lt ap
  have gt : 0 < h-A := by grind
  have td := Rat.mul_le_mul_of_nonneg_left hd tn
  have slack := Rat.mul_nonneg an (show 0 ≤ 3*(h-A)-2-2*t by grind)
  have bound : K+t*D ≤ h+2*t+3*A := by
    apply Rat.le_of_mul_le_mul_left _ gt
    grind
  have aux := Rat.mul_le_mul_of_nonneg_left bound hm
  have over := Rat.mul_nonneg an (show 0 ≤ h+2*t+3*A by grind)
  have cap : 2*(m-A)*(K+t*D) ≤ 2*m*(h+2*t+3*A) := by grind
  have eq : 2*m*(h+2*t+3*A)-(h-A)*(C+t*h)-(h*C+t*h^2) =
      4*h*t+4*t^2+A*(6*m+C+t*h) := by rw [he]; grind
  have ht := Rat.mul_le_mul_of_nonneg_left up hn
  have tt := Rat.mul_le_mul_of_nonneg_left up tn
  have f := Rat.mul_pos hp (show 0 < h-19 by grind)
  have mcap : 6*m+C+t*h < 5*h^2 := by grind
  have ma := Rat.mul_lt_mul_of_pos_left mcap ap
  have aa := Rat.mul_le_mul_of_nonneg_right ha (square h)
  grind

theorem small_deficit (a : Comparison.Near h t C m S) (ha : 2 ≤ A) (ha' : A ≤ 19)
    (hm : 0 ≤ m-A) (hk : (h-A)*(K-h) ≤ 2*A) (hd : (h-A)*D ≤ 2*h) :
    2*(m-A)*(K+t*D)-(h-A)*(C+t*h) < 2*(A-1)*S+h*C+t*h^2 := by
  have bound := small_deficit_budget a (by grind) ha' hm hk hd
  have s := (tail_slack a).2
  have x := Rat.mul_lt_mul_of_pos_left s (by grind : 0 < A)
  have y := Rat.mul_nonneg (show 0 ≤ A-2 by grind) (show 0 ≤ S by have := square h; grind)
  grind

theorem tail_upper (a : Comparison.Near h t C m S)
    (e : N=h+t) (hu : 25*t ≤ 12*N) : 2000*S < 159*N^3 := by
  obtain ⟨hp,tp,_,_,_,_,_,_⟩ := prelim a
  obtain ⟨hh,hl,_,_,_,hs⟩ := a
  have sn : 240 ≤ N := by grind
  have pn : 0 < N := by grind
  have q := Rat.mul_nonneg (show 0 ≤ 12*N-25*t by grind) (show 0 ≤ 51*N+50-50*t by grind)
  have f := Rat.mul_nonneg (Rat.le_of_lt pn) (show 0 ≤ N-240 by grind)
  have bound : 1250*t*(3*N-2*t+2) ≤ 1229*N^2 := by grind
  have m := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ t+1 by grind)
  have l := Rat.mul_le_mul_of_nonneg_right (show 1200*(t+1) ≤ 581*N by grind) (square N)
  have u := Rat.pow_pos (n:=3) pn
  rw [e] at m l u ⊢
  grind

theorem clique_exterior (a : Comparison.Near h t C m S)
    (e : N=h+t) (hu : 25*t ≤ 12*N)
    (bound : 7*u*N^3 ≤ 2000*S+1500*N^2) : u < 24 := by
  have tmax := tail_upper a e hu
  have hh := a.size
  have hl := a.lower
  have pn : 0 < N := by grind
  have f := Rat.mul_pos (Rat.pow_pos (n:=2) pn) (show 0 < 9*N-1500 by grind)
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (Rat.pow_pos (n:=3) pn))
  grind

theorem deleted_exterior (a : Comparison.Near h t C m S)
    (e : N=h+t) (bound : 7*u*N^3 ≤ 13000*h^2) : u < 3 := by
  have hh := a.size
  have hl := a.lower
  have pn : 0 < N := by grind
  have f := Rat.mul_pos (Rat.pow_pos (n:=2) pn) (show 0 < 21*N-4680 by grind)
  have q := Rat.mul_nonneg (show 0 ≤ 3*N-5*h by grind) (show 0 ≤ 3*N+5*h by grind)
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (Rat.pow_pos (n:=3) pn))
  grind

#print axioms high_deficit
#print axioms small_deficit
#print axioms clique_exterior
#print axioms deleted_exterior
end Lollipop.Rank.Near
