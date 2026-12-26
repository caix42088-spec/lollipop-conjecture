import TinyCheck
import Exterior
namespace Lollipop.Assembly.Residual
set_option maxHeartbeats 2200000
def Safe (N u q e B v s g y : Rat) : Prop :=
  let mm := 2*(N+u)+e
  e*v+2*s*u-4*B*u^2<0 ∨ (
    3*N ≤ mm ∧
    (11 ≤ N ∨ (N=9 ∧ u≤1 ∧ 30≤mm) ∨ (N=10 ∧ 40≤mm) ∨ (N=10 ∧ u≤1 ∧ 34≤mm)) ∧
    200*(v+2*u*g)<6*y*q*mm*N*u)

private theorem safe_cast {N u q e B v s g y : Int} (t : testU N u q e B v s g y = true) :
    Safe N u q e B v s g y := by
  unfold testU at t
  simp only [decide_eq_true_eq,← Rat.intCast_le_intCast,← Rat.intCast_lt_intCast,
    ← Rat.intCast_inj] at t
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,
    Rat.intCast_ofNat] at t
  exact t

def Valid (N q e B v s g y : Rat) (ok : Bool) : Prop :=
  0<B ∧ (4*B*e*v+(max 0 s)^2<0 ∨
    (ok=true ∧ s≤12*B ∧ e*v+6*s-36*B<0 ∧
     Safe N 1 q e B v s g y ∧ Safe N 2 q e B v s g y))
private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl

private theorem cast_all {N q e B v s g y : Int} {ok : Bool}
    (c : 0<B ∧ (4*B*e*v+(max 0 s)^2<0 ∨
    (((ok=true ∧ (s≤12*B ∧ e*v+6*s-36*B<0)) ∧
     testU N 1 q e B v s g y=true) ∧ testU N 2 q e B v s g y=true))) :
    Valid N q e B v s g y ok := by
  rcases c with ⟨p,no|⟨⟨⟨h,l⟩,a⟩,b⟩⟩
  · refine ⟨Rat.intCast_lt_intCast.mpr p, .inl ?_⟩
    have x := Rat.intCast_lt_intCast.mpr no
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,cast_max] at x
    exact x
  · have u := safe_cast a
    have w := safe_cast b
    simp only [← Rat.intCast_le_intCast,← Rat.intCast_lt_intCast] at l
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at l
    exact ⟨Rat.intCast_lt_intCast.mpr p, .inr ⟨h,l.1,l.2,u,w⟩⟩

def Data (N h a Z W F U G q : Rat) (ok : Bool) :=
  let y := h+1-2*a
  let e := h*(h-1)-2*a
  let B := y*F-6*(h*y+2*a+(N-h)*2*h)
  let Y := y*(G-3*max 2 (h-a)*(h*(h+1)+2*(N-h)*h))
  let g := y*W-B
  let v := (2*N+e)*g+Y-y*(U+Z)
  let s := e*y*W-(2*e+2*N)*B+Y
  Valid N q e B v s g y ok

theorem cast_raw {N h a Z W F U G q : Int} {ok : Bool} (t : raw N h a Z W F U G q ok=true) :
    Data N h a Z W F U G q ok := by
  simp only [raw,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
  have z := cast_all t
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,cast_max] at z
  exact z

variable {N q e B v s g y u m : Rat} {ok : Bool}

theorem restrict (c : Valid N q e B v s g y ok)
    (nu : 0≤u) (wit : 0 ≤ e*v+2*s*u-4*B*u^2) :
    ok=true ∧ u<3 ∧ Safe N 1 q e B v s g y ∧ Safe N 2 q e B v s g y := by
  rcases c with ⟨p,h|⟨k,j,l,x⟩⟩
  · have := Rat.mul_le_mul_of_nonneg_right (show s ≤ max 0 s by rw [Rat.max_def];split <;> grind) nu
    have := Rat.mul_nonneg (Rat.le_of_lt p) (show 0 ≤ e*v+2*max 0 s*u-4*B*u^2 by grind)
    have := Exterior.square (4*B*u-max 0 s)
    grind
  refine ⟨k,?_,x⟩
  apply Classical.byContradiction
  intro fail
  have a := Rat.mul_nonneg (show 0 ≤ u-3 by grind) (show 0 ≤ 12*B-s by grind)
  have b := Rat.mul_nonneg (Rat.le_of_lt p) (Exterior.square (u-3))
  grind

#print axioms cast_raw
#print axioms restrict
end Lollipop.Assembly.Residual
