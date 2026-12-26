import Optimizer

/-!
The scores in §3, multiplied by six. We keep the two small fractional
corrections as signed numerators. All comparisons use positive denominators.
-/
namespace Lollipop.Rank
set_option maxHeartbeats 1500000

structure Score where
  main : Int
  rem : Int
  den : Int

def Score.num (x : Score) : Int := x.den*x.main + x.rem

def Below (x y : Score) : Prop := x.num*y.den < y.num*x.den

def Z (n p : Int) : Score := ⟨shifted n p, -12*n, p⟩

def deleted (n p : Int) : Int :=
  shifted n p - 2*sum6 n (n-p) + 6*p*(n-p)

def W (n p : Int) : Score := ⟨deleted n p, 24*(n-p), p-2⟩

theorem Z_num (n p : Int) : (Z n p).num = Lollipop.num n p := by
  unfold Score.num Z Lollipop.num
  dsimp
  grind

/-- Equation (I), first form, after multiplication by 6 p (p−2). -/
theorem W_num (n p : Int) :
    p*(W n p).num = (p-2)*(Z n p).num +
    p*(p-2)*(-2*sum6 n (n-p)+6*p*(n-p)+12) + 6*(6*p-4)*(n-p) := by
  unfold Score.num Z W deleted
  dsimp
  grind

theorem Below.trans {x y z : Score} (a : Below x y) (b : Below y z)
    (hx : 0 < x.den) (hy : 0 < y.den) (hz : 0 < z.den) : Below x z := by
  unfold Below at *
  have e := Int.mul_lt_mul_of_pos_right a hz
  have f := Int.mul_lt_mul_of_pos_right b hx
  apply Int.lt_of_mul_lt_mul_right (a:=y.den) _ (by omega)
  grind

def Small (x : Score) : Prop :=
  0 < x.den ∧ -25*x.den < x.rem ∧ x.rem < 25*x.den

theorem by_margin {x y : Score} (a : Small x) (b : Small y)
    (h : x.main + 50 ≤ y.main) : Below x y := by
  have hx := Int.mul_lt_mul_of_pos_right a.2.2 b.1
  have hy := Int.mul_lt_mul_of_pos_right b.2.1 a.1
  have hh := Int.mul_le_mul_of_nonneg_right h
    (Int.mul_nonneg (Int.le_of_lt a.1) (Int.le_of_lt b.1))
  unfold Below Score.num
  grind

def Band (n p : Int) : Prop := n ≤ 2*p ∧ 3*p ≤ 2*n

theorem Z_small {n p : Int} (hn : 145 ≤ n) (hp : Band n p) : Small (Z n p) := by
  unfold Band at hp
  unfold Small Z
  dsimp
  omega

theorem W_small {n p : Int} (hn : 145 ≤ n) (hp : Band n p) : Small (W n p) := by
  unfold Band at hp
  unfold Small W
  dsimp
  omega

/-- The polynomial portions of (II). -/
def G (n p : Int) : Int :=
  let t := n-p
  2*t*(p-1)*(r n p-3*p)+3*p^2+4*p*t-9*p+2*t-12

theorem ii_Z (n p : Int) : (Z n (p+1)).main - (Z n p).main = G n p := by
  change shifted n (p+1)-shifted n p = _
  rw [adjacent]
  unfold G g r
  dsimp
  grind

theorem ii_W (n p : Int) :
    (W n (p+1)).main - (W n p).main = G n p + 6*(2*p*(n-p)+(n-p)-p-1) := by
  have e := ii_Z n p
  unfold W deleted sum6
  unfold Z at e
  dsimp at *
  grind

theorem iii (n p : Int) :
    (W n p).main - (Z n (p+1)).main =
      -2*p*(n-p)*(r n p+5)-3*p^2+9*p+12 := by
  have e := ii_Z n p
  unfold G Z r at e
  unfold W deleted Z sum6 r
  dsimp at *
  grind

def V (n p : Int) : Int := r n p + 3*p - (n-p)

theorem iv (n p : Int) :
    (W n p).main - (Z n (p-1)).main =
      2*(n-p+1)*(p-3)*V n p+3*p^2-21*p+6*(n-p)+6 := by
  have e := ii_Z n (p-1)
  rw [show p-1+1=p by omega] at e
  unfold G Z r at e
  unfold W deleted Z sum6 V r
  dsimp at *
  grind

theorem shift_r (n p : Int) : r n (p+1) = r n p+n-10*p-5 := by
  unfold r
  grind

theorem shift_V (n p : Int) : V n (p+1) = r n p-6*p-1 := by
  unfold V
  rw [shift_r]
  omega

private theorem square3 (x : Int) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  rw [show x^2 = x*x by grind, Int.mul_emod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with e | e | e <;> rw [e] <;> decide

private theorem square9 (x : Int) : x^2 % 9 = 0 ∨ x^2 % 9 = 1 ∨ x^2 % 9 = 4 ∨ x^2 % 9 = 7 := by
  rw [show x^2 = x*x by grind, Int.mul_emod]
  have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases h with e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide

private theorem square7 (x : Int) : x^2 % 7 = 0 ∨ x^2 % 7 = 1 ∨ x^2 % 7 = 4 ∨ x^2 % 7 = 2 := by
  rw [show x^2 = x*x by grind, Int.mul_emod]
  have h : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases h with e | e | e | e | e | e | e <;> rw [e] <;> decide

theorem exclude_steps (n p : Int) : r n p - 3*p ≠ -4 ∧ r n p - 3*p ≠ -10 := by
  have h := square3 (n-p)
  have e : r n p = (n-p)^2+3*(n*p-2*p^2) := by unfold r; grind
  omega

theorem exclude_six (n p : Int) : r n p ≠ -6 := by
  have h := square9 (2*n+p)
  have g := square3 p
  have e : (2*n+p)^2 = 4*r n p + 21*p^2 := by unfold r; grind
  omega

theorem rare_values {n p : Int} (hl : -5 ≤ r n p) (hu : r n p < 0) :
    r n p = -5 ∨ r n p = -3 := by
  have h := square7 (2*n+p)
  have e : (2*n+p)^2 = 4*r n p + 21*p^2 := by unfold r; grind
  omega

end Lollipop.Rank
