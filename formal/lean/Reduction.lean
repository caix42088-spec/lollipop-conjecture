/-
  Auxiliary inequalities used in the graph-to-block reduction. The Cauchy
  bound, substituting upper estimates in a negative quadratic deduction,
  and the change of variables for the unbounded parameter ranges.
-/
import Init
namespace Lollipop.Reduction
set_option maxHeartbeats 4000000

theorem square (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have := Rat.pow_nonneg (n:=2) (show 0 ≤ -x by grind)
    grind

def sumsq : List Rat → Rat
  | [] => 0
  | x::xs => x^2+sumsq xs

theorem squares_bound (xs : List Rat) (a b : Rat) :
    2*a*b*xs.sum ≤ a^2*sumsq xs + (xs.length:Rat)*b^2 := by
  induction xs with
  | nil => simp [sumsq] <;> grind
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,sumsq]
    have := square (a*x-b)
    grind

theorem cauchy (xs : List Rat) : xs.sum^2 ≤ (xs.length:Rat)*sumsq xs := by
  cases xs with
  | nil => simp [sumsq] <;> grind
  | cons x xs =>
    have h := squares_bound (x::xs) ((x::xs).length:Rat) (x::xs).sum
    have p : (0:Rat) < ((x::xs).length:Rat) := by
      rw [List.length_cons]
      have : 0 ≤ (xs.length:Rat) := Rat.natCast_nonneg
      grind
    apply Rat.le_of_mul_le_mul_left _ p
    grind

/-- Use the actual list of nonedge resistances (or one whole row).
    r is the number of entries, H is the known contribution to K from
    incident edges under Foster, and u is an upper bound on the list sum.
    The graph hypotheses supply a degree bound lo, and base+4*sumsq. -/
theorem improved_deduction {xs : List Rat} {r u H d m p lo base : Rat}
    (count : (xs.length:Rat)=r) (hr : 0 < r) (hd : lo ≤ d)
    (hq : base+4*sumsq xs ≤ d) (hx : xs.sum ≤ u)
    (nonneg : 0 ≤ m) (hp : p ≤ m) (small : 4*u ≤ r*p) :
    2*m*(H+xs.sum)-d ≤ 2*m*(H+u)-max lo (base+4*u^2/r) := by
  have lin := Rat.mul_le_mul_of_nonneg_left hx nonneg
  rw [Rat.max_def]
  split
  · have h := cauchy xs
    rw [count] at h
    have cap := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt hr)
    have slack := Rat.mul_nonneg (show 0 ≤ u-xs.sum by grind)
      (show 0 ≤ 2*m*r-4*(u+xs.sum) by grind)
    have weight := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt hr)
    have inv := Rat.div_mul_cancel (a:=4*u^2) (show r ≠ 0 by grind)
    apply Rat.le_of_mul_le_mul_left _ hr
    grind
  · grind

/-- Cycle estimates imply that at least half the path budget is lost. -/
theorem half_budget {h t K D Sh : Rat}
    (hh : 2 ≤ h) (ht : 0 ≤ t) (hk : 12*K ≤ h*(h+1)*(h+2))
    (hd : 6*D ≤ h*(h+2)) (hs : 6*Sh=h*(h+1)*(h+2+3*t)) :
    Sh ≤ 2*(Sh-K-t*D) := by
  have pos := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h-1 by grind)
  have bound := Rat.mul_le_mul_of_nonneg_left (show 4*D ≤ h*(h+1) by grind) ht
  grind

theorem weak_loss {N Sh B Th d : Rat} (hn : 0 ≤ N)
    (hb : Sh ≤ 2*B) (ht : Th ≤ N*Sh) (hd : 0 ≤ d) : Th-d ≤ 2*N*B := by
  have := Rat.mul_le_mul_of_nonneg_left hb hn
  grind

/-- The tail estimate 4B >= 3N*ell gives the desired concave bound. -/
theorem tail_envelope {N SN T B ell L d Th H : Rat}
    (hn : 0 < N) (hl : 0 < ell) (ht : 0 ≤ T) (hr : 0 ≤ L)
    (loss : Th-d ≤ 2*N*B) (strong : 3*N*ell ≤ 4*B)
    (witness : ell*H ≤ ell*(2*(N+L)*SN-T)-L*(2*(N+L)*B-Th+d)) :
    3*N*(H-2*N*SN) ≤ 2*SN^2 := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left loss hr
  have h₂ := Rat.mul_le_mul_of_nonneg_right strong (square L)
  have h₃ := Rat.mul_nonneg (Rat.le_of_lt hl) ht
  have cap : 2*H ≤ 4*(N+L)*SN-3*N*L^2 := by
    apply Rat.le_of_mul_le_mul_left _ hl
    grind
  have h₄ := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt hn)
  have := square (3*N*L-2*SN)
  grind

/-- The lower bound on B before using the quadratic witness. -/
theorem beta_bound {N h A Sh K D M t x v w μ β : Rat}
    (hh : 0 < h) (ht : 0 ≤ t) (ha : 0 ≤ A)
    (hs : 6*Sh=h*(h+1)*(3*N+2-2*h)) (tx : t=N-h)
    (hk : K ≤ h+A*M) (hd : D ≤ h*M) (hm : M ≤ h*μ)
    (hx : h=N*x) (hw : h*w=1) (hv : 2*A=v*h^2)
    (hb : 6*β=(1+w)*(3-2*x+2*x*w)-6*(x*w^2)-3*(2-2*x+x*v)*μ) :
    N^3*x^2*β ≤ Sh-K-t*D := by
  have cap₁ := Rat.mul_le_mul_of_nonneg_left hm ha
  have cap₂ := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hh)
  have cap₃ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hd cap₂) ht
  have id : N^3*x^2*β=Sh-h-(A+t*h)*h*μ := by
    have eq₁ : N*(3-2*x+2*x*w)=3*N+2-2*h := by
      have a : N*x*w=1 := by rw [← hx,hw]
      grind
    have eq₂ : h*(1+w)=h+1 := by grind
    have eq₃ : N*(2-2*x+x*v)=2*t+h*v := by grind
    have eq₄ : N*h^2*(1+w)*(3-2*x+2*x*w)=6*Sh := by
      rw [hs,← eq₁,← eq₂]
      grind
    have eq₅ : N*h^2*x*w^2=h := by
      have f : N*h^2*x*w^2=(N*x)*(h*w)^2 := by grind
      rw [f,hw,← hx]
      grind
    have eq₆ : N*h^2*(2-2*x+x*v)=2*(A+t*h)*h := by
      have f : N*h^2*(2-2*x+x*v)=h^2*(2*t+h*v) := by rw [←eq₃]; grind
      rw [f]
      grind
    have expr : 6*(N*h^2*β)=6*(Sh-h-(A+t*h)*h*μ) := by
      have g : N*h^2*(6*β)=6*(Sh-h-(A+t*h)*h*μ) := by
        rw [hb]
        have m (b j k l z : Rat) : b*(j-6*k-3*l*z)=b*j-6*(b*k)-3*(b*l)*z := by grind
        have k : N*h^2*(x*w^2)=h := by
          have q (a b c : Rat) : a*(b*c)=a*b*c := by grind
          rw [q, eq₅]
        have j : N*h^2*((1+w)*(3-2*x+2*x*w))=6*Sh := by
          have q (a b c : Rat) : a*(b*c)=a*b*c := by grind
          rw [q,eq₄]
        rw [m, j, k, eq₆]
        grind
      grind
    have h' : N^3*x^2*β=N*h^2*β := by rw [hx]; grind
    grind
  rw [id]
  grind

/-- Recover the scaled inequality in Comparison.normalized from (10). -/
theorem scaling {N ell u B SN H r x c y s z V : Rat}
    (hn : 0 < N) (nr : N*r=1)
    (rank : 2*ell=N^2*x^2*c) (extra : u=N^2*y)
    (sb : SN=N^3*s) (bb : B=N^3*z) (score : H=N^5*V)
    (bound : ell*H ≤ ell*(2*(N+ell)*(SN-B)+2*u*(SN-2*B))-2*B*u^2) :
    x^2*c*V ≤ x^2*c*((2*r+x^2*c)*(s-z)+2*y*(s-2*z))-4*z*y^2 := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=7) hn)
  have a : N^7*(x^2*c*V)=2*ell*H := by rw [rank,score]; grind
  have b : N^7*(x^2*c*((2*r+x^2*c)*(s-z)+2*y*(s-2*z))-4*z*y^2) =
      2*ell*(2*(N+ell)*(SN-B)+2*u*(SN-2*B))-4*B*u^2 := by
    rw [extra,sb,bb]
    grind
  rw [a,b]
  grind

#print axioms Lollipop.Reduction.improved_deduction
#print axioms Lollipop.Reduction.half_budget
#print axioms Lollipop.Reduction.tail_envelope
#print axioms Lollipop.Reduction.beta_bound
#print axioms Lollipop.Reduction.scaling

end Lollipop.Reduction
