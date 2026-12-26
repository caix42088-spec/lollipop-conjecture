/-
  Integer proof of the lollipop optimizer, using only Lean's Init.
  Polynomial formulas are attached to the graph by the manuscript.
  No external executable is trusted by the theorems below.
-/
import Init

namespace Lollipop

set_option maxHeartbeats 1800000

local macro "zpos" : tactic =>
  `(tactic| (repeat first | omega | apply Int.mul_nonneg | apply Int.pow_nonneg | apply Int.add_nonneg))

/-- Sign polynomial for the one-step difference. -/
def g (n p : Int) : Int :=
  2*n^3*(p-1) + n*(-12*p^3+6*p^2+10*p+2) + 10*p^4-4*p^3-7*p^2-11*p-12

/-- The positive zero in p is (1+sqrt 21)*n/10. -/
def r (n p : Int) : Int := n^2+n*p-5*p^2

def sum6 (n t : Int) : Int := t*(t+1)*(3*n-2*t-1)
def weight6 (n t : Int) : Int :=
  (2*n+1)*t*(t+1)*(2*t+1)-3*t^2*(t+1)^2-3*n*t*(t+1)

theorem path_sums (n t : Int) :
    sum6 n 0 = 0 ∧ weight6 n 0 = 0 ∧
    sum6 n t - sum6 n (t-1) = 6*t*(n-t) ∧
    weight6 n t - weight6 n (t-1) = 6*(2*t-1)*t*(n-t) := by
  unfold sum6 weight6
  grind

/-- Six times the outward score, with 12n/p added to make it a polynomial. -/
def shifted (n p : Int) : Int :=
  let t := n-p
  let h := p-1
  let s6 := t*(t+1)*(3*n-2*t-1)
  let q6 := (2*n+1)*t*(t+1)*(2*t+1)-3*t^2*(t+1)^2-3*n*t*(t+1)
  (p*h+2*t)*s6-q6 + 3*p*h^2 + 6*t*h^2 + 6*t*(p+1) + 12

/-- Numerator with denominator 6p. -/
def num (n p : Int) : Int := p*shifted n p-12*n

/-- This is precisely equation (3) after multiplication by 6p. -/
theorem score_numerator (n p : Int) :
    let h := p-1
    let t := n-p
    num n p =
      p*((p*h+2*t)*sum6 n t-weight6 n t+3*p*h^2+6*t*h^2)+6*t*h*(p+2) := by
  unfold num shifted sum6 weight6
  dsimp
  grind

theorem orientation {n p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p) :
    4*(n-p) ≤ p*(p*(p-1)-2*(n-p)+2) := by
  have h : 0 ≤ p*(p*(p-3)-2) + (2*p+4)*(2*p-n) := by
    have h₁ : 0 ≤ (p-4)*(p+1) := by zpos
    have h₂ : p*(p-3)-2=(p-4)*(p+1)+2 := by grind
    zpos
  grind

/-- Cross multiplication compares the scores exactly at positive p,q. -/
def less (n p q : Int) : Prop := num n p*q < num n q*p

theorem adjacent (n p : Int) :
    shifted n (p+1)-shifted n p = g n p := by
  unfold shifted g
  dsimp
  grind

theorem cross_difference (n p : Int) :
    num n (p+1)*p - num n p*(p+1) = p*(p+1)*g n p+12*n := by
  unfold num
  rw [← adjacent]
  grind

private theorem integer_factors_nat (i : Nat) :
    ∃ a b : Int, (i:Int)*((i:Int)-1) = 2*a ∧ (i:Int)^3-(i:Int) = 6*b := by
  induction i with
  | zero => exact ⟨0,0,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨a+(i:Int), b+a+(i:Int), ?_, ?_⟩ <;> simp only [Int.natCast_add, Int.natCast_one] <;> grind

theorem integer_factors {x : Int} (hx : 0 ≤ x) :
    ∃ a b : Int, x*(x-1)=2*a ∧ x^3-x=6*b := by
  have h := integer_factors_nat x.toNat
  rwa [Int.toNat_of_nonneg hx] at h

theorem six_dvd_g {n p : Int} (hn : 0 ≤ n) (hp : 0 ≤ p) :
    ∃ z : Int, g n p = 6*z := by
  obtain ⟨_,b,_,hb⟩ := integer_factors hn
  obtain ⟨a,c,ha,hc⟩ := integer_factors hp
  refine ⟨2*b*(p-1)+n*(-2*p^3+p^2+2*p)+(10*p-4)*c+a-2*(p+1), ?_⟩
  unfold g
  grind

private theorem positive_t {p t : Int} (hp : 4 ≤ p) (ht : 1 ≤ t)
    (hpt : t ≤ p) (hr : 0 ≤ r (p+t) (p+1)) : 0 < g (p+t) p := by
  have hid : g (p+t) p =
      2*p*t*r (p+t) (p+1) + 8*p^2*t + 20*p*t +
      2*t*(p-t)*(5*p+t) + 3*(p-4)*(p+1) + 2*t := by
    unfold r g
    grind
  have h : 0 ≤ 2*p*t*r (p+t) (p+1) + 8*p^2*t + 20*p*t +
      2*t*(p-t)*(5*p+t) + 3*(p-4)*(p+1) := by zpos
  omega

private theorem negative_t {p t : Int} (hp : 4 ≤ p) (ht : 1 ≤ t)
    (hn : 11 ≤ p+t) (hr : r (p+t) p ≤ 0) : g (p+t) p < 0 := by
  by_cases hpt : p ≤ 2*t
  · have ht3 : 3 ≤ t := by omega
    have hid : -g (p+t) p = 2*p*t*(-r (p+t) p) + 6*p*t*(t-3) +
        2*p*t + 3*p*(2*t-p) + 2*t*(t-1)*(t+1) + 9*p + 12 := by
      unfold r g
      grind
    have h : 0 ≤ 2*p*t*(-r (p+t) p) + 6*p*t*(t-3) +
        2*p*t + 3*p*(2*t-p) + 2*t*(t-1)*(t+1) + 9*p := by zpos
    omega
  · have hid : -g (p+t) p = 2*p*t*(2*p*(p-2*t)+t*(p-t)) +
        (2*p-8)*p^2*t + 3*p^2*(t-1) + 5*p*t*(p-2) + 2*t^2*(3*p+t) +
        (9*p-2*t) + 12 := by
      unfold g
      grind
    have h : 0 ≤ 2*p*t*(2*p*(p-2*t)+t*(p-t)) +
        (2*p-8)*p^2*t + 3*p^2*(t-1) + 5*p*t*(p-2) + 2*t^2*(3*p+t) +
        (9*p-2*t) := by zpos
    omega


theorem sign_left {n p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p) (ht : p < n)
    (hr : 0 ≤ r n (p+1)) : 0 < g n p := by
  have H : 0 ≤ r (p+(n-p)) (p+1) := by rwa [show p+(n-p)=n by omega]
  have hh := positive_t (by omega : 4 ≤ p) (by omega : 1 ≤ n-p) (by omega) H
  rwa [show p+(n-p)=n by omega] at hh

theorem sign_right {n p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p) (ht : p < n)
    (hr : r n p ≤ 0) : g n p < 0 := by
  have H : r (p+(n-p)) p ≤ 0 := by rwa [show p+(n-p)=n by omega]
  have hh := negative_t (by omega : 4 ≤ p) (by omega : 1 ≤ n-p) (by omega) H
  rwa [show p+(n-p)=n by omega] at hh

theorem step_up {n p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p)
    (hg : 0 ≤ g n p) : less n p (p+1) := by
  have e := cross_difference n p
  have v : 0 ≤ p*(p+1)*g n p := by zpos
  unfold less
  omega

theorem step_down {n p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p)
    (hg : g n p < 0) : less n (p+1) p := by
  obtain ⟨z,hz⟩ := six_dvd_g (by omega : 0 ≤ n) (by omega : 0 ≤ p)
  have e := cross_difference n p
  have v : 0 ≤ p*(p+1)*(-6-g n p) + 6*p*(p-3) + 12*(2*p-n) := by zpos
  have id : p*(p+1)*(-6-g n p) + 6*p*(p-3) + 12*(2*p-n) =
      -(p*(p+1)*g n p+12*n) := by grind
  have w : 0 < 6*p*(p-3) := Int.mul_pos (by omega) (by omega)
  have u : 0 ≤ p*(p+1)*(-6-g n p) := by zpos
  unfold less
  omega

theorem one_step {n p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p) :
    less n p (p+1) ∨ less n (p+1) p := by
  by_cases h : 0 ≤ g n p
  · exact .inl (step_up hn hp h)
  · exact .inr (step_down hn hp (by omega))

private theorem trans {n a b c : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : less n a b) (hbc : less n b c) : less n a c := by
  unfold less at *
  have e := Int.mul_lt_mul_of_pos_right hab hc
  have f := Int.mul_lt_mul_of_pos_right hbc ha
  apply Int.lt_of_mul_lt_mul_right (a:=b) _ (by omega)
  grind

theorem root_mono {n p q : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p) (hpq : p ≤ q) :
    r n q ≤ r n p := by
  have h : 0 ≤ (q-p)*(5*(q+p)-n) := by zpos
  have id : r n p-r n q=(q-p)*(5*(q+p)-n) := by unfold r; grind
  omega

/-- The integer definition of the winning core size, with k=floor(a*n). -/
def optimum (n k : Int) : Int := if 0 ≤ g n k then k+1 else k

theorem ascent {n k p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p)
    (hk : 0 ≤ r n k) (ht : p < n) (hw : p < optimum n k) :
    less n p (p+1) := by
  apply step_up hn hp
  unfold optimum at hw
  split at hw
  · rename_i h
    by_cases he : p=k
    · rwa [he]
    have b := root_mono (n:=n) (p:=p+1) (q:=k) hn (by omega) (by omega)
    have s := sign_left hn hp ht (by omega)
    omega
  · have b := root_mono (n:=n) (p:=p+1) (q:=k) hn (by omega) (by omega)
    have s := sign_left hn hp ht (by omega)
    omega

theorem descent {n k p : Int} (hn : 11 ≤ n) (hp : n ≤ 2*p)
    (hk : n ≤ 2*k) (hr : r n (k+1)<0) (ht : p < n) (hw : optimum n k ≤ p) :
    less n (p+1) p := by
  apply step_down hn hp
  by_cases he : p=k
  · subst p
    unfold optimum at hw
    split at hw <;> omega
  · have hkp : k+1 ≤ p := by unfold optimum at hw; split at hw <;> omega
    have b := root_mono (n:=n) (p:=k+1) (q:=p) hn (by omega) hkp
    exact sign_right hn hp ht (by omega)

private theorem climb {n a : Int} (hn : 11 ≤ n) (ha : n ≤ 2*a)
    (d : Nat) (hd : 0 < d)
    (hf : ∀ p : Int, a ≤ p → p < a+d → less n p (p+1)) :
    less n a (a+d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    have h := hf (a+d) (by omega) (by omega)
    rw [show a+↑(d+1)=a+(d:Int)+1 by omega]
    by_cases hz : d=0
    · subst d
      simpa using h
    · have h' := ih (by omega) (fun p l u => hf p l (by omega))
      exact trans (by omega) (by omega) (by omega) h' h

private theorem fall {n a : Int} (hn : 11 ≤ n) (ha : n ≤ 2*a)
    (d : Nat) (hd : 0 < d)
    (hf : ∀ p : Int, a ≤ p → p < a+d → less n (p+1) p) :
    less n (a+d) a := by
  induction d with
  | zero => omega
  | succ d ih =>
    have h := hf (a+d) (by omega) (by omega)
    rw [show a+↑(d+1)=a+(d:Int)+1 by omega]
    by_cases hz : d=0
    · subst d
      simpa using h
    · have h' := ih (by omega) (fun p l u => hf p l (by omega))
      exact trans (by omega) (by omega) (by omega) h h'

theorem optimizer {n k : Int} (hn : 11 ≤ n) (hk : n ≤ 2*k) (ht : k < n)
    (hr0 : 0 ≤ r n k) (hr1 : r n (k+1) < 0) :
    n ≤ 2*optimum n k ∧ optimum n k ≤ n ∧
    ∀ p : Int, n ≤ 2*p → p ≤ n → p ≠ optimum n k → less n p (optimum n k) := by
  have b : n ≤ 2*optimum n k ∧ optimum n k ≤ n := by
    unfold optimum; split <;> constructor <;> omega
  refine ⟨b.1,b.2,?_⟩
  intro p hp hpn hne
  by_cases h : p < optimum n k
  · have e : p+↑(optimum n k-p).toNat=optimum n k := by omega
    have v := climb hn hp (optimum n k-p).toNat (by omega)
      (fun q l u => ascent (k:=k) hn (by omega) hr0 (by omega) (by omega))
    rwa [e] at v
  · have e : optimum n k+↑(p-optimum n k).toNat=p := by omega
    have v := fall hn b.1 (p-optimum n k).toNat (by omega)
      (fun q l u => descent (k:=k) hn (by omega) hk hr1 (by omega) l)
    rwa [e] at v


/-- The same integer square root used by optimizer.py. -/
def root21 (n : Int) : Int := ((21*n^2).toNat.sqrt : Int)
def pivot (n : Int) : Int := (n+root21 n)/10
def choose (n : Int) : Int := optimum n (pivot n)

private theorem pow_two_int (x : Int) : x^2=x*x := by grind

private theorem root_sides (n : Int) :
    0 ≤ root21 n ∧ (root21 n)^2 ≤ 21*n^2 ∧ 21*n^2 < (root21 n+1)^2 := by
  have hn : 0 ≤ 21*n^2 := Int.mul_nonneg (by decide) (Int.sq_nonneg n)
  have hl := Int.ofNat_le.mpr (Nat.sqrt_le (21*n^2).toNat)
  have hu := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt (21*n^2).toNat)
  rw [Int.natCast_mul, Int.toNat_of_nonneg hn] at hl
  rw [Int.natCast_mul, Int.toNat_of_nonneg hn] at hu
  unfold root21
  constructor
  · omega
  · constructor
    · simpa only [pow_two_int] using hl
    · simpa only [pow_two_int, Nat.succ_eq_add_one, Int.natCast_add, Int.natCast_one] using hu

theorem pivot_bounds {n : Int} (hn : 11 ≤ n) :
    n ≤ 2*pivot n ∧ pivot n < n ∧ 0 ≤ r n (pivot n) ∧ r n (pivot n+1) < 0 := by
  obtain ⟨hp,hl,hu⟩ := root_sides n
  have low : 10*pivot n ≤ n+root21 n := by unfold pivot; omega
  have high : n+root21 n < 10*(pivot n+1) := by unfold pivot; omega
  have hd : 10 ≤ root21 n := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_self_le_mul_self (show 0 ≤ root21 n+1 by omega) (by omega : root21 n+1 ≤ 10)
    have v := Int.mul_self_le_mul_self (show 0 ≤ 11 by decide) hn
    simp only [pow_two_int] at hu
    omega
  have slo : 0 ≤ 10*pivot n - n := by omega
  have nn : 0 < n*n := Int.mul_pos (by omega) (by omega)
  have rl := Int.mul_self_le_mul_self slo (show 10*pivot n - n ≤ root21 n by omega)
  have ru := Int.mul_self_le_mul_self (show 0 ≤ root21 n+1 by omega)
    (show root21 n+1 ≤ 10*(pivot n+1)-n by omega)
  have h0 : 0 ≤ r n (pivot n) := by
    have h : 20*r n (pivot n)=21*n^2-(10*pivot n-n)^2 := by unfold r; grind
    simp only [pow_two_int] at hl h
    omega
  have h1 : r n (pivot n+1) < 0 := by
    have h : 20*r n (pivot n+1)=21*n^2-(10*(pivot n+1)-n)^2 := by unfold r; grind
    simp only [pow_two_int] at hu h
    omega
  have hw : n ≤ 2*pivot n := by
    apply Classical.byContradiction
    intro h
    have lo : 0 ≤ (n+1-2*(pivot n+1))*(3*n+5+10*(pivot n+1)) := by zpos
    have id : 4*r n (pivot n+1) = (n+1-2*(pivot n+1))*(3*n+5+10*(pivot n+1))
        + (n-9)*(n+1)+4 := by unfold r; grind
    have eq : 0 ≤ (n-9)*(n+1) := by zpos
    omega
  have hn' : pivot n < n := by
    apply Classical.byContradiction
    intro h
    have v := root_mono (p:=n) (q:=pivot n) hn (by omega) (by omega)
    have id : r n n = -3*(n*n) := by unfold r; grind
    omega
  exact ⟨hw,hn',h0,h1⟩

/-- For every integer n≥11 the executable rule selects the sole maximizer of
    the explicit outward score on the entire half-interval n/2 ≤ p ≤ n. -/
theorem unique_optimum {n : Int} (hn : 11 ≤ n) :
    n ≤ 2*choose n ∧ choose n ≤ n ∧
    ∀ p : Int, n ≤ 2*p → p ≤ n → p ≠ choose n → less n p (choose n) := by
  obtain ⟨a,b,c,d⟩ := pivot_bounds hn
  exact optimizer hn a b c d

theorem small_values :
    choose 6 = 4 ∧ choose 7 = 4 ∧ choose 8 = 5 ∧ choose 9 = 5 ∧ choose 10 = 6 := by
  decide +kernel

#print axioms Lollipop.unique_optimum
#print axioms Lollipop.small_values

end Lollipop
