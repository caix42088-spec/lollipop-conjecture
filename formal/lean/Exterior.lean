/-
  A uniform proof for h <= N/3, and the preliminary lower bounds for
  all n>=145. This file has no input from the finite computations.
-/
import Init

namespace Lollipop.Exterior

set_option maxHeartbeats 3500000

theorem square (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- Quantities assumed here are elementary consequences of the cycle,
    chord-counting, Foster and complement bounds from the paper. -/
structure Profile (h A K D : Rat) : Prop where
  order : 2 ≤ h
  missing : 0 ≤ A
  cycleK : 12*K ≤ h*(h+1)*(h+2)
  cycleD : 6*D ≤ h*(h+2)
  foster : 4*K ≤ 4*h+A*(h+1)
  chords : 2*D ≤ 3*h+A
  dense : 4 ≤ h → A ≤ 2 → D ≤ h

/-- 24 times B - 3(h+t)ell/4, with ell=h(h-1)/2-A. -/
def diff (h A K D t : Rat) :=
  4*h*(h+1)*(h+2+3*t) - 24*(K+t*D) - 9*(h+t)*(h*(h-1)-2*A)

theorem slope {h A K D : Rat} (p : Profile h A K D) :
    0 ≤ 3*h^2+21*h-24*D+18*A := by
  have hn : 0 ≤ h := by have := p.order; grind
  have := p.missing
  by_cases h5 : h ≤ 5
  · have cd := p.cycleD
    have aux := Rat.mul_nonneg hn (show 0 ≤ 13-h by grind)
    grind
  · have cd := p.chords
    have aux := Rat.mul_nonneg hn (show 0 ≤ h-5 by grind)
    grind

theorem initial {h A K D : Rat} (p : Profile h A K D) : 0 ≤ diff h A K D (2*h) := by
  have hn : 0 ≤ h := by have := p.order; grind
  have na := Rat.mul_nonneg hn p.missing
  unfold diff
  by_cases h4 : h ≤ 4
  · have ck := p.cycleK
    have cd := Rat.mul_le_mul_of_nonneg_left p.cycleD hn
    have aux := Rat.mul_nonneg hn (Rat.add_nonneg
      (Rat.mul_nonneg hn (show 0 ≤ 41-9*h by grind)) (by decide : (0:Rat) ≤ 4))
    grind
  · have cf := p.foster
    have cd := Rat.mul_le_mul_of_nonneg_left p.chords hn
    by_cases ha : A ≤ 2
    · have dense := Rat.mul_le_mul_of_nonneg_left (p.dense (by grind) ha) hn
      have aux := Rat.mul_nonneg hn (show 0 ≤ h^2+15*h-16 by
        have := square h
        grind)
      have rem := Rat.mul_nonneg (show 0 ≤ 48*h-6 by grind) p.missing
      grind
    · have rem := Rat.mul_nonneg (show 0 ≤ 24*h-6 by grind) (show 0 ≤ A-2 by grind)
      have aux := Rat.mul_nonneg (show 0 ≤ h-4 by grind)
        (show 0 ≤ (h-3)^2+h+3 by have := square (h-3); grind)
      grind

theorem long_exterior {h A K D t : Rat} (p : Profile h A K D) (ht : 2*h ≤ t) :
    0 ≤ diff h A K D t := by
  have base := initial p
  have step := Rat.mul_nonneg (show 0 ≤ t-2*h by grind) (slope p)
  unfold diff at *
  grind

/-- 6250 F(n). -/
def F (n : Rat) := 134*n^5+125*n^4

/-- The path bound multiplied through by denominators. Here S=(n^3-n)/6. -/
theorem tail_target {n : Rat} (hn : 145 ≤ n) :
    6250*(18*(n-1)*(n^3-n) + (n-1)*n^2*(n+1)^2) < 54*F n := by
  have nn : 0 ≤ n := by grind
  have p4 := square (n^2)
  have p3 := Rat.mul_nonneg nn (square n)
  have a := Rat.mul_nonneg p4 (show 0 ≤ 493*n-56000 by grind)
  have b := Rat.mul_pos (show 0 < n by grind) (show 0 < 59375*n-56250 by grind)
  unfold F
  grind

/-- Preliminary orientation lower estimate, multiplied by 6. -/
def score6 (n p : Rat) :=
  let t := n-p
  (p*(p-1)+2*t)*t*(t+1)*(3*n-2*t-1) -
  ((2*n+1)*t*(t+1)*(2*t+1)-3*t^2*(t+1)^2-3*n*t*(t+1))

private def sc (n b : Rat) :=
  let a := 50*n-b
  (b*(b-50)+100*a)*a*(a+50)*(150*n-2*a-50) -
    (2500*(2*n+1)*a*(a+50)*(2*a+50)-150*a^2*(a+50)^2-375000*n*a*(a+50))

private theorem rescale (n p : Rat) : sc n (50*p)=312500000*score6 n p := by
  unfold sc score6
  dsimp
  grind

private def c0 (z : Rat) := 78125000*z-117187500*z^2+117187500*z^3-58593750*z^4+9765625*z^5
private def c1 (z : Rat) := -68750000+50000000*z+120312500*z^2-106250000*z^3+25390625*z^4
private def c2 (z : Rat) := 46750000-171500000*z+84000000*z^2-8750000*z^3
private def c3 (z : Rat) := -22110000+24345000*z-44237500*z^2
private def c4 (z : Rat) := 2321600-308000*z

private def expansion (n z : Rat) :=
  c0 z + n*(c1 z + n*(c2 z + n*(c3 z + n*(c4 z+n*11168))))

private theorem expand (n z : Rat) :
    sc n (28*n+25*z) = 2*expansion n z + 300000*F n := by
  unfold sc F expansion c0 c1 c2 c3 c4
  dsimp
  grind

private theorem unit_powers {x : Rat} (lo : -1 ≤ x) (hi : x ≤ 1) (i : Nat) :
    -1 ≤ x^i ∧ x^i ≤ 1 := by
  induction i with
  | zero => grind
  | succ i ih =>
    have a := Rat.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ 1+x^i by grind)
    have b := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1+x^i by grind)
    have c := Rat.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ 1-x^i by grind)
    have d := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1-x^i by grind)
    rw [Rat.pow_succ]
    grind

private theorem coeffs {z : Rat} (lo : -1 ≤ z) (hi : z ≤ 1) :
    -380859375 ≤ c0 z ∧ -370703125 ≤ c1 z ∧ -217500000 ≤ c2 z ∧
    -90692500 ≤ c3 z ∧ 2013600 ≤ c4 z := by
  have h₂ := unit_powers lo hi 2
  have h₃ := unit_powers lo hi 3
  have h₄ := unit_powers lo hi 4
  have h₅ := unit_powers lo hi 5
  unfold c0 c1 c2 c3 c4
  grind

private theorem expansion_positive {n z : Rat} (hn : 145 ≤ n)
    (lo : -1 ≤ z) (hi : z ≤ 1) : 0 < expansion n z := by
  obtain ⟨a,b,c,d,e⟩ := coeffs lo hi
  have nn : 0 ≤ n := by grind
  have A : 2013600 ≤ c4 z+n*11168 := by grind
  have B := Rat.mul_le_mul_of_nonneg_left A nn
  have C : 200000000 ≤ c3 z+n*(c4 z+n*11168) := by grind
  have D := Rat.mul_le_mul_of_nonneg_left C nn
  have E : 200000000 ≤ c2 z+n*(c3 z+n*(c4 z+n*11168)) := by grind
  have G := Rat.mul_le_mul_of_nonneg_left E nn
  have H : 200000000 ≤ c1 z+n*(c2 z+n*(c3 z+n*(c4 z+n*11168))) := by grind
  have I := Rat.mul_le_mul_of_nonneg_left H nn
  unfold expansion
  grind

/-- Every p with |p-14n/25| ≤ 1/2 has edge-only score above F(n).
    This statement is multiplied by 6*6250 throughout. -/
theorem rounded_target {n p : Rat} (hn : 145 ≤ n)
    (lo : 28*n-25 ≤ 50*p) (hi : 50*p ≤ 28*n+25) :
    6*F n < 6250*score6 n p := by
  let z := (50*p-28*n)/25
  have id : 50*p=28*n+25*z := by
    have := Rat.div_mul_cancel (a:=50*p-28*n) (by decide : (25:Rat) ≠ 0)
    unfold z
    grind
  have pos := expansion_positive (z:=z) hn (by grind) (by grind)
  have eq := rescale n p
  rw [id,expand] at eq
  grind

#print axioms Lollipop.Exterior.long_exterior
#print axioms Lollipop.Exterior.tail_target
#print axioms Lollipop.Exterior.rounded_target

end Lollipop.Exterior
