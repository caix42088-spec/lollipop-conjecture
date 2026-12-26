import RankSmall
/-!
Correctness of the accelerated positive-part sums used in the finite check.
All correction terms use the same scale 6 times the denominator as the base.
-/
namespace Lollipop.Rank.SmallOrder
set_option maxHeartbeats 1300000

def sumBefore (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sumBefore f i + f i

private theorem truncate {f : Nat → Nat} {k j : Nat}
    (h : k ≤ j) (z : ∀ i, k ≤ i → i < j → f i = 0) : sumBefore f j = sumBefore f k := by
  induction j with
  | zero => rw [show k=0 by omega]
  | succ j ih =>
    by_cases e : k = j+1
    · rw [e]
    rw [sumBefore, z j (by omega) (by omega), Nat.add_zero]
    exact ih (by omega) (fun i l u => z i l (by omega))

private def poly (a j k : Int) :=
  12*k*j*(a-j)+2*k*(k-1)*(2*k-1)-6*a*k*(k-1)

private theorem polynomial_prefix {k j a : Nat} (h : k ≤ j) (l : k+j ≤ a) :
    (sumBefore (fun i => 12*(j-i)*(a-(j+i))) k : Int) = poly a j k := by
  induction k with
  | zero =>
    simp only [sumBefore, Int.natCast_zero, poly]
    grind
  | succ k ih =>
    rw [sumBefore, Int.natCast_add, ih (by omega) (by omega)]
    simp only [Int.natCast_mul, Int.natCast_sub (by omega : k ≤ j),
      Int.natCast_sub (by omega : j+k ≤ a), Int.natCast_add, Int.natCast_one, poly]
    grind

theorem tail_sum (t m j : Nat) :
    tail6 t m j = sumBefore (fun i => 12*(j-i)*(2*t-(m+j+i))) j := by
  let a := 2*t-m
  let k := min j (a-j)
  have id : (fun i => 12*(j-i)*(2*t-(m+j+i))) =
      (fun i => 12*(j-i)*(a-(j+i))) := by
    funext i
    rw [show 2*t-(m+j+i) = a-(j+i) by omega]
  rw [id, truncate (k:=k) (by omega) (by
    intro i lo hi
    rw [show a-(j+i) = 0 by omega, Nat.mul_zero])]
  change 12*k*j*(a-j) + 2*k*(k-1)*(2*k-1)-6*a*k*(k-1) = _
  by_cases ke : k = 0
  · rw [ke]
    simp [sumBefore]
  have e := polynomial_prefix (j:=j) (a:=a) (k:=k) (by omega) (by omega)
  have i : ((12*k*j*(a-j) + 2*k*(k-1)*(2*k-1):Nat):Int) -
      ((6*a*k*(k-1):Nat):Int) = poly a j k := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : j ≤ a),
      Int.natCast_sub (by omega : 1 ≤ k), Int.natCast_sub (by omega : 1 ≤ 2*k),
      Int.natCast_one, poly]
    grind
  omega

private theorem sum_zero {f : Nat → Nat} (n : Nat) (h : ∀ j, 1 ≤ j → f j = 0) :
    sumTo f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, h _ (by omega), ih]

private theorem tail_zero {t m j : Nat} (h : 2*t ≤ m+1) (hj : 1 ≤ j) :
    tail6 t m j = 0 := by
  unfold tail6
  simp [show 2*t-m-j = 0 by omega]

private theorem orientation_bound {t m j d : Nat} (h : 2*t ≤ m+1) (hj : 1 ≤ j) :
    2*d*(m+1-2*t)+4*d*j*t ≤ 2*d*j*(m+j) := by
  have e : m+1-2*t ≤ j*(m+j-2*t) := by
    have q := Nat.mul_le_mul_right (m+j-2*t) hj
    omega
  have g := Nat.mul_le_mul_left (2*d) e
  have q : 2*d*(j*(m+j-2*t)) + 4*d*j*t = 2*d*j*(m+j) := by
    rw [← Nat.mul_assoc, show 4*d*j*t = 2*d*j*(2*t) by grind,
      ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

/-- The shortcut for a uniformly outward tail contributes exactly zero. -/
theorem Lvalue_full (n p : Nat) :
    let t := n-p
    let m := c2 p+t
    Lvalue n p = ⟨p*j6 n p t-12*n +
      sumTo (fun j => p*tail6 t m j+6*(p-1)*(4*t+4*p*j*t-2*p*j*(m+j))) t, p⟩ := by
  unfold Lvalue
  dsimp only
  split
  · rename_i h
    congr 2
    symm
    apply sum_zero
    intro j hj
    rw [tail_zero h.2 hj]
    have g := orientation_bound (d:=p) h.2 hj
    have z : 4*(n-p)+4*p*j*(n-p)-2*p*j*(c2 p+(n-p)+j) = 0 := by omega
    rw [z]
    simp
  · rfl

theorem Dvalue_full (n p : Nat) :
    let t := n-p
    let m := c2 p+t-1
    let den := p*(p-2)
    let gpos := 4*t*(p-2)+2*t
    let gneg := (p+3)*(p-2)
    Dvalue n p = ⟨den*(j6 n p t+6*p*t-2*s6 n t)+24*p*t+6*(p-2)*(gneg-gpos) +
      sumTo (fun j => den*tail6 t m j + 6*(4*p*t+4*den*j*t-2*den*j*(m+j)) +
        6*(p-2)*(gpos+4*den*j*t-(gneg+2*den*j*(m+j)))) t, den⟩ := by
  unfold Dvalue
  dsimp only
  split
  · rename_i h
    congr 2
    symm
    apply sum_zero
    intro j hj
    rw [tail_zero h.2.2 hj]
    have g := orientation_bound (d:=p*(p-2)) h.2.2 hj
    have z : 4*p*(n-p)+4*(p*(p-2))*j*(n-p)-2*(p*(p-2))*j*(c2 p+(n-p)-1+j) = 0 := by omega
    have w : 4*(n-p)*(p-2)+2*(n-p)+4*(p*(p-2))*j*(n-p) -
        ((p+3)*(p-2)+2*(p*(p-2))*j*(c2 p+(n-p)-1+j)) = 0 := by omega
    rw [z,w]
    simp
  · rfl


local macro "npos" : tactic =>
  `(tactic| (repeat first | omega | apply Int.mul_nonneg | apply Int.pow_nonneg | apply Int.add_nonneg))

theorem s6_int {n t : Nat} (ht : t ≤ n) :
    (s6 n t : Int) = sum6 n t := by
  by_cases hz : n = 0
  · have h : t=0 := by omega
    simp [hz,h,s6,sum6]
  unfold s6 sum6
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_sub (by omega : 1 ≤ 3*n-2*t),
    Int.natCast_sub (by omega : 2*t ≤ 3*n), Int.natCast_one]
  rfl

private theorem weight_pos {n t : Int} (ht : 0 ≤ t) (hn : t ≤ n) :
    0 ≤ weight6 n t := by
  by_cases hz : t = 0
  · unfold weight6; rw [hz]; grind
  have id : weight6 n t = t*(t+1)*((t-1)^2+(4*t-1)*(n-t)) := by
    unfold weight6
    grind
  rw [id]
  npos

theorem q6_int {n t : Nat} (ht : t ≤ n) :
    (q6 n t : Int) = weight6 n t := by
  have h : (((2*n+1)*t*(t+1)*(2*t+1):Nat):Int) -
      ((3*t^2*(t+1)^2+3*n*t*(t+1):Nat):Int) = weight6 n t := by
    unfold weight6
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.natCast_pow]
    grind
  have q := weight_pos (t:=t) (n:=n) (by omega) (by omega)
  unfold q6
  rw [Int.natCast_sub (by omega), h]

private theorem shifted_lower {n p : Int} (hp : 2 ≤ p) (hn : p ≤ n) :
    2*sum6 n (n-p)+6*(n-p)*(p+1)+12 ≤ shifted n p := by
  have id : shifted n p = 2*sum6 n (n-p)+6*(n-p)*(p+1)+12+
      ((p-2)*(p+1)*sum6 n (n-p) +
      (n-p)*(n-p+1)*((n-p)^2+2*p*(n-p)+(p-1))+
      3*p*(p-1)^2+6*(n-p)*(p-1)^2) := by
    unfold sum6 shifted
    dsimp
    grind
  have s : 0 ≤ sum6 n (n-p) := by unfold sum6; npos
  have pos : 0 ≤ (p-2)*(p+1)*sum6 n (n-p) +
      (n-p)*(n-p+1)*((n-p)^2+2*p*(n-p)+(p-1))+
      3*p*(p-1)^2+6*(n-p)*(p-1)^2 := by npos
  omega

theorem j6_int {n p : Nat} (hp : 2 ≤ p) (hn : p ≤ n) :
    (j6 n p (n-p) : Int) = shifted n p := by
  have id : (((p*(p-1)+2*(n-p))*s6 n (n-p)+3*p*(p-1)^2+6*(n-p)*(p-1)^2+
      6*(n-p)*(p+1)+12:Nat):Int) - (q6 n (n-p):Int) = shifted n p := by
    rw [q6_int (by omega)]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.natCast_pow,
      Int.natCast_sub hn, Int.natCast_sub (by omega : 1 ≤ p), s6_int (by omega : n-p ≤ n)]
    unfold shifted sum6 weight6
    dsimp
    grind
  have h := shifted_lower (n:=n) (p:=p) (by omega) (by omega)
  have s : 0 ≤ sum6 n ((n:Int)-p) := by unfold sum6; npos
  have pos : 0 ≤ 6*((n:Int)-p)*((p:Int)+1) := by npos
  unfold j6
  rw [Int.natCast_sub (by omega), id]

/-- No truncated subtraction in the natural-number base of Z. -/
theorem Lbase_int {n p : Nat} (hp : 2 ≤ p) (hn : p ≤ n) :
    ((p*j6 n p (n-p)-12*n:Nat):Int) = (Z n p).num := by
  have h := shifted_lower (n:=n) (p:=p) (by omega) (by omega)
  have s : 0 ≤ sum6 n ((n:Int)-p) := by unfold sum6; npos
  have pos : 0 ≤ 6*((n:Int)-p)*((p:Int)-1) := by npos
  have e : 6*((n:Int)-p)*((p:Int)+1) = 6*((n:Int)-p)*((p:Int)-1)+12*((n:Int)-p) := by grind
  have f := Int.mul_le_mul_of_nonneg_left (show 12*((n:Int)-p)+12 ≤ shifted n p by omega)
    (by omega : 0 ≤ (p:Int))
  have g : 12*(n:Int) ≤ (p:Int)*(12*((n:Int)-p)+12) := by
    have v : 0 ≤ 12*((n:Int)-p)*((p:Int)-1) := by npos
    grind
  have id : ((p*j6 n p (n-p):Nat):Int) - ((12*n:Nat):Int) = (Z n p).num := by
    rw [Int.natCast_mul, j6_int hp hn, Int.natCast_mul, Z_num]
    rfl
  have b : 0 ≤ (Z n p).num := by
    rw [Z_num]
    unfold Lollipop.num
    omega
  rw [Int.natCast_sub (by omega), id]

/-- The natural-number base for D uses an extra factor p in the denominator. -/
theorem Dbase_int {n p : Nat} (hp : 4 ≤ p) (hn : p ≤ n) :
    ((p*(p-2)*(j6 n p (n-p)+6*p*(n-p)-2*s6 n (n-p))+24*p*(n-p):Nat):Int) =
    (p:Int)*(W n p).num := by
  have id : ((j6 n p (n-p)+6*p*(n-p):Nat):Int) - ((2*s6 n (n-p):Nat):Int) =
      deleted n p := by
    simp only [Int.natCast_add, Int.natCast_mul, j6_int (by omega : 2 ≤ p) hn,
      Int.natCast_sub hn, s6_int (by omega : n-p ≤ n)]
    unfold deleted
    grind
  have h := shifted_lower (n:=n) (p:=p) (by omega) (by omega)
  have u : 0 ≤ 6*((n:Int)-p)*((p:Int)+1) := by npos
  have v : 0 ≤ 6*(p:Int)*((n:Int)-p) := by npos
  have b : 0 ≤ deleted n p := by unfold deleted; omega
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega), id]
  simp only [Int.natCast_mul, Int.natCast_sub hn, Int.natCast_sub (by omega : 2 ≤ p)]
  unfold W Score.num
  dsimp
  grind

#print axioms tail_sum
#print axioms Dvalue_full
#print axioms Lbase_int
#print axioms Dbase_int
end Lollipop.Rank.SmallOrder
