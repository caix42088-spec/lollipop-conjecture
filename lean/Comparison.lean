/-
  Scalar comparisons for a possible witnessing block.
  All inequalities use rational arithmetic with cleared denominators.
-/
import Init
namespace Lollipop.Comparison
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem square (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have := Rat.pow_nonneg (n:=2) (show 0 ≤ -x by grind)
    grind

/-- Dimensionless witness bound. V is divided by N^5, z=B₀/N³,
    y=(L-ell)/N², and ell/N²=x²c/2. -/
theorem normalized {x r c s β z V y : Rat}
    (hx : 0 < x) (hr : 0 ≤ r) (hc : 0 < c) (hy : 0 ≤ y)
    (hz : x^2*β ≤ z)
    (bound : x^2*c*V ≤ x^2*c*((2*r+x^2*c)*(s-z)+2*y*(s-2*z))-4*z*y^2) :
    c*(V-(2*r+x^2*c)*(s-x^2*β)) ≤ 2*y*c*(s-2*x^2*β)-4*β*y^2 := by
  have x2 := Rat.pow_pos (n:=2) hx
  have a := Rat.mul_pos x2 hc
  have b : 0 ≤ 2*r+x^2*c+4*y := by grind
  have slack := Rat.mul_nonneg (show 0 ≤ z-x^2*β by grind)
    (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt a) b)
      (Rat.mul_nonneg (by decide : (0:Rat) ≤ 4) (square y)))
  apply Rat.le_of_mul_le_mul_left _ x2
  grind

/-- The sign conditions of the closed-box certificates imply strict exclusion.
    W = V - (2r+x²c)(s-x²β) and G = F(n)/N^5 - (2r+x²c)(s-x²β). -/
theorem exclude {c β U G W y : Rat} (hc : 0 < c) (hb : 0 < β) (hy : 0 ≤ y)
    (bound : c*W ≤ 2*y*c*U - 4*β*y^2)
    (hg : 0 < G) (sign : U < 0 ∨ 0 < 4*β*G-c*U^2) : W < G := by
  rcases sign with neg|pos
  · have slope := Rat.mul_nonneg (Rat.mul_nonneg hy (Rat.le_of_lt hc))
      (show 0 ≤ -U by grind)
    have loss := Rat.mul_nonneg (Rat.le_of_lt hb) (square y)
    have : W ≤ 0 := by
      apply Rat.le_of_mul_le_mul_left _ hc
      grind
    grind
  · have aux := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt hb)
    have slack := square (4*β*y-c*U)
    have gap := Rat.mul_pos hc pos
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (Rat.mul_pos hc hb))
    grind

/-- Conversion from the integer-scaled forms B, U, G and J in Domain.lean. -/
theorem decode {c β U G : Rat} (b s g : Rat)
    (eb : b=6000*β) (es : s=6000*U) (eg : g=150000*G)
    (hb : 0 < b) (hg : 0 < g) (h : s < 0 ∨ 0 < 4*b*g-25*c*s^2) :
    0 < β ∧ 0 < G ∧ (U < 0 ∨ 0 < 4*β*G-c*U^2) := by
  rw [eb,es,eg] at h
  grind

/-- Inputs in the region [13/25,3/5], written without fractions.
    C=h(h+1)/2, m=C+t, S=S_t and E0=h*C+t*h^2. -/
structure Near (h t C m S : Rat) : Prop where
  size : 144 ≤ h
  lower : 2*h ≤ 3*t
  upper : t ≤ h
  clique : 2*C=h*(h+1)
  edges : m=C+t
  path : 6*S=t*(t+1)*(3*h+2+t)

variable {h t C m S : Rat}

theorem prelim (a : Near h t C m S) :
    0 < h ∧ 0 < t ∧ 0 < C ∧ 0 < m ∧ m ≤ t*h ∧ 2*m*h < h*C+t*h^2 ∧
    3*m*t < 4*S ∧ 0 < S := by
  obtain ⟨hh,ht,up,hc,hm,hs⟩ := a
  have hp : 0 < h := by grind
  have tp : 0 < t := by grind
  have cp := Rat.mul_pos hp (show 0 < h+1 by grind)
  have s₁ := Rat.mul_nonneg (show 0 ≤ 3*t-2*h by grind) (show 0 ≤ h-2 by grind)
  have s₂ := Rat.mul_pos hp (show 0 < h-11 by grind)
  have th : C < t*(h-2) := by grind
  have s₃ := Rat.mul_pos hp (show 0 < t*(h-2)-C by grind)
  have k₁ := Rat.mul_nonneg (show 0 ≤ 3*(t+1)-2*h by grind)
    (show 0 ≤ 3*h+2+t by grind)
  have k₂ := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ 3*(3*h+2+t)-11*h by grind)
  have k₃ := Rat.mul_pos hp (show 0 < 7*h-243 by grind)
  have k₄ : 9*m < 2*(t+1)*(3*h+2+t) := by grind
  have k₅ := Rat.mul_lt_mul_of_pos_left k₄ tp
  have id₁ : 2*m*h=2*C*h+2*t*h := by rw [hm]; grind
  have id₂ : t*((t+1)*(3*h+2+t))=6*S := by rw [hs]; grind
  have mt := Rat.mul_pos (show 0 < m by grind) tp
  have end₁ : 2*m*h < h*C+t*h^2 := by grind
  have end₂ : 3*m*t < 4*S := by grind
  exact ⟨hp,tp,by grind,by grind,by grind,end₁,end₂,by grind⟩

/-- Case A>=3, using M<=3A/(4h), K<=h+A*M, D<=h*M. -/
theorem many_missing (a : Near h t C m S)
    {A M K D : Rat} (ha : 3 ≤ A) (hm : 0 ≤ m-A)
    (diam : 4*h*M ≤ 3*A) (hk : K ≤ h+A*M) (hd : D ≤ h*M) :
    2*(m-A)*(K+t*D) < 2*A*S+h*C+t*h^2 := by
  obtain ⟨hp,tp,_,_,mt,me,ms,_⟩ := prelim a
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
  grind

/-- A short bound for the perturbed core, with 1 <= A <= 2. -/
theorem small_missing (a : Near h t C m S)
    {A K D : Rat} (ha : 1 ≤ A) (ha' : A ≤ 2) (hm : 0 ≤ m-A)
    (hk : (h-A)*(K-h) ≤ 2*A) (hd : (h-A)*D ≤ 2*h) :
    2*(m-A)*(K+t*D)-(h-A)*(C+t*h) < 2*A*S+h*C+t*h^2 := by
  obtain ⟨hp,tp,cp,mp,_,_,_,_⟩ := prelim a
  obtain ⟨hh,hl,up,hc,he,hs⟩ := a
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
  have eq : 2*m*(h+2*t+3*A)-(h-A)*(C+t*h) - (h*C+t*h^2) =
      4*h*t+4*t^2+A*(6*m+C+t*h) := by
    rw [he]
    grind
  have ht := Rat.mul_le_mul_of_nonneg_left up hn
  have tt := Rat.mul_le_mul_of_nonneg_left up tn
  have f := Rat.mul_pos hp (show 0 < h-19 by grind)
  have mcap : 6*m+C+t*h < 5*h^2 := by grind
  have ma := Rat.mul_lt_mul_of_pos_left mcap ap
  have aa := Rat.mul_le_mul_of_nonneg_right ha (square h)
  have last : 2*(m-A)*(K+t*D)-(h-A)*(C+t*h) - (h*C+t*h^2) < 13*A*h^2 := by grind
  have q := Rat.mul_nonneg (square t) (show 0 ≤ 2+t by grind)
  have w := Rat.mul_nonneg tn (show 0 ≤ 3*h+2+t by grind)
  have ts := Rat.mul_pos tp (show 0 < t-30 by grind)
  have u := Rat.mul_lt_mul_of_pos_left (show 13*h < t^2 by grind) hp
  have st : 13*h^2 < 2*S := by grind
  have fin := Rat.mul_lt_mul_of_pos_left st ap
  grind

/-- A perfect clique has an excess at most 3N²/2. Every additional unit
    of cycle rank decreases the envelope by at least 7N³/1000. -/
theorem clique_gap (a : Near h t C m S) {D N : Rat}
    (hd : (h+1)*D=2*h) (e : N=h+t) :
    1000*(2*m*(h+t*D)-h*(C+t*h)-(h*C+t*h^2)) < 7*N^3 := by
  obtain ⟨hp,tp,cp,mp,_,_,_,_⟩ := prelim a
  obtain ⟨hh,hl,up,hc,he,hs⟩ := a
  have eq : 2*m*(h+t*D)-h*(C+t*h)-(h*C+t*h^2)=2*h*t+2*t^2*D := by
    rw [he]
    grind
  have du : D ≤ 2 := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < h+1 by grind)
    grind
  have dc := Rat.mul_le_mul_of_nonneg_left du (square t)
  have slack := Rat.mul_nonneg (show 0 ≤ h-t by grind) (show 0 ≤ 3*h+5*t by grind)
  have ub : 2*(2*h*t+2*t^2*D) ≤ 3*N^2 := by
    rw [e]
    grind
  have hn : 0 < N := by grind
  have hi := Rat.mul_pos (Rat.pow_pos (n:=2) hn) (show 0 < 7*N-1500 by grind)
  grind

#print axioms Lollipop.Comparison.normalized
#print axioms Lollipop.Comparison.exclude
#print axioms Lollipop.Comparison.many_missing
#print axioms Lollipop.Comparison.small_missing
#print axioms Lollipop.Comparison.clique_gap

end Lollipop.Comparison
