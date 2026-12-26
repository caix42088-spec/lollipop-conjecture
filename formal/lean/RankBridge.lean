import Rank
namespace Lollipop.Rank
set_option maxHeartbeats 1600000

def value (n : Int) (c : Candidate) : Rat :=
  ((score n c).num : Rat) / ((score n c).den : Rat) / 6

theorem fraction_lt {a b c d : Int} (hb : 0 < b) (hd : 0 < d) (h : a*d < c*b) :
    (a:Rat) / (b:Rat) / 6 < (c:Rat) / (d:Rat) / 6 := by
  have e := Rat.intCast_lt_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at e
  have pb := Rat.intCast_pos.mpr hb
  have pd := Rat.intCast_pos.mpr hd
  have h₆ : (0:Rat) < 6 := by decide
  rw [Rat.div_lt_iff h₆, Rat.div_mul_cancel (by decide : (6:Rat) ≠ 0), Rat.div_lt_iff pb]
  have id : (c:Rat) / (d:Rat) * (b:Rat) = (c:Rat) * (b:Rat) / (d:Rat) := by
    rw [Rat.div_def, Rat.div_def]
    grind
  rw [id,Rat.lt_div_iff pd]
  exact e

theorem Loses.lt {n : Int} {x y : Candidate} (e : Loses n x y) : value n x < value n y :=
  fraction_lt e.1 e.2.1 e.2.2

/-- The signs used to select orientations in §2.1, after clearing denominators. -/
theorem directions {n p : Int} (hn : 145 ≤ n) (hp : Band n p) :
    let t := n-p
    4*t ≤ p*(p*(p-1)-2*t+2) ∧
    p*(p-2) ≤ (4*t-3)*(p-2)+2*t ∧
    4*t ≤ (p-2)*(p*(p-1)-2*t) ∧
    p*(p-2)+3*(p-2)+(4*p-6)*t ≤ p*(p-2)*(p*(p-1)-2*t) := by
  dsimp
  have e := orientation (by omega : 11 ≤ n) hp.1
  unfold Band at hp
  have b : 10*p ≤ p*(p-1)-2*(n-p) := by
    have h := Int.mul_nonneg (by omega : 0 ≤ p) (by omega : 0 ≤ p-13)
    grind
  have t := Int.mul_nonneg (by omega : 0 ≤ 4*(n-p)-3-p) (by omega : 0 ≤ p-2)
  have d := Int.mul_le_mul_of_nonneg_left b (by omega : 0 ≤ p-2)
  have f := Int.mul_nonneg (by omega : 0 ≤ p-3) (by omega : 0 ≤ 10*p)
  have g : 10*p ≤ (p-2)*(p*(p-1)-2*(n-p)) := by grind
  have j := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ p)
  have w := Int.mul_nonneg (by omega : 0 ≤ 4*p-6) (by omega : 0 ≤ p-(n-p))
  have z := Int.sq_nonneg p
  refine ⟨e, ?_, by omega, ?_⟩ <;> grind

/-- The exact cross-products in (II)–(IV). -/
def diff (x y : Score) : Int := x.num*y.den-y.num*x.den

theorem ii_cross_Z (n p : Int) :
    diff (Z n (p+1)) (Z n p) = p*(p+1)*G n p+12*n := by
  unfold diff Score.num
  have h := ii_Z n p
  unfold Z at *
  dsimp at *
  rw [show shifted n (p+1) = G n p + shifted n p by omega]
  grind

theorem ii_cross_W (n p : Int) :
    diff (W n (p+1)) (W n p) =
    (p-1)*(p-2)*(G n p + 6*(2*p*(n-p)+(n-p)-p-1))-24*(n-2) := by
  unfold diff Score.num
  have h := ii_W n p
  unfold W at *
  dsimp at *
  rw [show deleted n (p+1) = G n p + 6*(2*p*(n-p)+(n-p)-p-1)+deleted n p by omega]
  grind

theorem iii_cross (n p : Int) :
    diff (W n p) (Z n (p+1)) =
    (p-2)*(p+1)*(-2*p*(n-p)*(r n p+5)-3*p^2+9*p+24) +
    24*(n-p)*(p+1)+12*(n-p-1)*(p-2) := by
  unfold diff Score.num
  have h := iii n p
  unfold Z W at *
  dsimp at *
  rw [show deleted n p = -2*p*(n-p)*(r n p+5)-3*p^2+9*p+12+shifted n (p+1) by omega]
  grind

theorem iv_cross (n p : Int) :
    p*diff (W n p) (Z n (p-1)) =
    p*(p-2)*(p-1)*(2*(n-p+1)*(p-3)*V n p+3*p^2-21*p+6*(n-p)+18) +
    12*n*(p-2)+6*(6*p-4)*(n-p)*(p-1) := by
  unfold diff Score.num
  have h := iv n p
  unfold Z W at *
  dsimp at *
  rw [show deleted n p =
    2*(n-p+1)*(p-3)*V n p+3*p^2-21*p+6*(n-p)+6+shifted n (p-1) by omega]
  grind

#print axioms directions
#print axioms Loses.lt
end Lollipop.Rank
