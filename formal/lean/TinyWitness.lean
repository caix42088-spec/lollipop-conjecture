import TinyCast
import AssemblyReduction
namespace Lollipop.Assembly.Residual
set_option maxHeartbeats 2200000

variable {N h a Z W F U G q H L K D m r P Y J B g v s y e u : Rat} {ok : Bool}

theorem expansion
    (hn : 0≤N) (nu : 0≤u) (rp : 0<r) (py : 0<y)
    (target : Z≤6*H)
    (cap : B≤6*y*P)
    (wit : r*H ≤ Blocks.bound N W U P Y r (r+u))
    (ee : e=2*r)
    (ge : g=6*y*W-B)
    (ve : v=(2*N+e)*g+6*y*Y-y*(6*U+Z))
    (se : s=e*y*(6*W)-(2*e+2*N)*B+6*y*Y) :
    0 ≤ e*v+2*s*u-4*B*u^2 := by
  have t := Rat.mul_nonneg (show 0 ≤ r+u by grind) (show 0 ≤ N+r+u by grind)
  have := Rat.mul_le_mul_of_nonneg_left cap t
  have := Rat.mul_le_mul_of_nonneg_left target (Rat.mul_nonneg (Rat.le_of_lt py) (Rat.le_of_lt rp))
  have h := Rat.mul_le_mul_of_nonneg_left wit (Rat.le_of_lt py)
  unfold Blocks.bound at h
  rw [ve,se,ge,ee]
  grind

theorem impossible (safe : Safe N u q e B v s g y)
    (ee : e=2*r) (me : m=N+r+u)
    (nn : 0≤m) (py : 0<y)
    (target : Z≤6*H) (cap : B≤6*y*P)
    (ge : g=6*y*W-B)
    (ve : v=(2*N+e)*g+6*y*Y-y*(6*U+Z))
    (wit : 0 ≤ e*v+2*s*u-4*B*u^2)
    (bound : 3*N≤2*m →
      (11≤N ∨ (N=9 ∧ u≤1 ∧ 15≤m) ∨ (N=10 ∧ 20≤m) ∨ (N=10 ∧ u≤1 ∧ 17≤m)) →
      100*H ≤ 100*(2*m*(W-P)-U+Y)-q*m*N*u) :
    False := by
  rcases safe with e'|⟨dense,rules,tax⟩
  · grind
  have c := bound (by grind) (by grind)
  have d := Rat.mul_le_mul_of_nonneg_left cap nn
  have p := Rat.mul_le_mul_of_nonneg_left target (Rat.le_of_lt py)
  have l := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt py)
  have f : 2*(N+u)+e=2*m := by grind
  have id : v+2*u*g=2*m*g+6*y*Y-y*(6*U+Z) := by rw [ve,me,ee];grind
  rw [id,f,ge] at tax
  grind

theorem force_zero
    (hn : 9≤N) (hh : 2≤h) (fit : h≤N) (a0 : 0≤a) (a1 : a≤1)
    (er : h*(h-1)-2*a=2*r)
    (rp : 0<r) (me : m=N+r+u) (nu : 0≤u) (discrete : u<3 → u=0 ∨ u=1 ∨ u=2)
    (target : Z≤6*H)
    (kp : (h+1-2*a)*(K-h)≤2*a)
    (dp : (h+1-2*a)*D≤2*h)
    (pe : P=F-K-(N-h)*D)
    (ye : Y=G-deduction h (N-h) (max 2 (h-a)))
    (wit : r*H ≤ Blocks.bound N W U P Y r (m-N))
    (cost : 0<u → u≤2 → 3*N≤2*m →
      (11≤N ∨ (N=9 ∧ u≤1 ∧ 15≤m) ∨ (N=10 ∧ 20≤m) ∨ (N=10 ∧ u≤1 ∧ 17≤m)) →
      100*H ≤ 100*(2*m*(W-P)-U+Y)-q*m*N*u)
    (check : Data N h a Z (6*W) (6*F) (6*U) (6*G) q ok) :
    ok=true ∧ u=0 := by
  let y := h+1-2*a
  let e := h*(h-1)-2*a
  let B := y*(6*F)-6*(h*y+2*a+(N-h)*2*h)
  let J := y*(6*G-3*max 2 (h-a)*(h*(h+1)+2*(N-h)*h))
  let g := y*(6*W)-B
  let v := (2*N+e)*g+J-y*(6*U+Z)
  let s := e*y*(6*W)-(2*e+2*N)*B+J
  have py : 0<y := by unfold y;grind
  have ge : g=6*y*W-B := by unfold g;grind
  have eq : J=6*y*Y := by rw [ye]; unfold J deduction choose;grind
  have ve : v=(2*N+e)*g+6*y*Y-y*(6*U+Z) := by unfold v;rw [eq]
  have se : s=e*y*(6*W)-(2*e+2*N)*B+6*y*Y := by unfold s;rw [eq]
  have cap : B≤6*y*P := by
    have := Rat.mul_le_mul_of_nonneg_left dp (show 0 ≤ N-h by grind)
    unfold B y; rw [pe];grind
  rw [show m-N=r+u by grind] at wit
  have e₁ : e=2*r := er
  have f := expansion (by grind : 0≤N) nu rp py target cap wit e₁ ge ve se
  obtain ⟨k,small,l,t⟩ := restrict check nu f
  refine ⟨k,?_⟩
  by_cases z : u=0
  · exact z
  have both : u=1 ∨ u=2 := (discrete small).resolve_left z
  have safe : Safe N u q e B v s g y := by
    rcases both with h|h
    · rw [h];exact l
    · rw [h];exact t
  exact False.elim (impossible safe e₁ me (by grind) py target cap ge ve f
    (cost (by grind) (by grind)))

#print axioms force_zero
end Lollipop.Assembly.Residual
