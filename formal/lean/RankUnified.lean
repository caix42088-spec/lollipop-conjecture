import RankCorrection
import RankReport
namespace Lollipop.Rank.SmallOrder
set_option maxHeartbeats 1400000

theorem twice_c2 (p : Nat) : 2*c2 p = p*(p-1) := by
  by_cases h : p = 0
  · subst p; decide
  obtain ⟨a,_,e,_⟩ := integer_factors (by omega : 0 ≤ (p:Int))
  have id : ((p*(p-1):Nat):Int) = 2*a := by
    rw [Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ p), Int.natCast_one, e]
  unfold c2
  omega

private theorem shortcut {n p : Nat} (hn : 145 ≤ n) (hp : Band n p) :
    let t := n-p
    let m := c2 p+t
    (4*t ≤ 2*p*(m+1-2*t) ∧ 2*t ≤ m+1) ∧
    (4*p*t ≤ 2*(p*(p-2))*(m-1+1-2*t) ∧
      4*t*(p-2)+2*t ≤ (p+3)*(p-2)+2*(p*(p-2))*(m-1+1-2*t) ∧ 2*t ≤ m-1+1) ∧
    (p+3)*(p-2) ≤ 4*t*(p-2)+2*t := by
  obtain ⟨l,g,d,_⟩ := directions (by omega : 145 ≤ (n:Int)) hp
  unfold Band at hp
  have c : 2*(c2 p:Int) = (p:Int)*((p:Int)-1) := by
    have e := congrArg Int.ofNat (twice_c2 p)
    change ((2*c2 p:Nat):Int) = ((p*(p-1):Nat):Int) at e
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ p)] at e
    exact e
  have b : n-p ≤ c2 p := by
    have e := Int.mul_nonneg (by omega : 0 ≤ (p:Int)) (by omega : 0 ≤ (p:Int)-3)
    have h : (p:Int)*((p:Int)-1) = (p:Int)*((p:Int)-3)+2*(p:Int) := by grind
    omega
  have eq : c2 p + (n-p) - 1 + 1 = c2 p + (n-p) := by omega
  have dp := Int.mul_le_mul_of_nonneg_left d (by omega : 0 ≤ (p:Int))
  dsimp only
  rw [eq]
  have h₀ : (p+3)*(p-2) ≤ 4*(n-p)*(p-2)+2*(n-p) := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ p),
      Int.natCast_sub (by omega : p ≤ n)]
    grind
  have ld : 4*(n-p) ≤ 2*p*(c2 p+(n-p)+1-2*(n-p)) := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one,
      Int.natCast_sub (by omega : 2*(n-p) ≤ c2 p+(n-p)+1), Int.natCast_sub (by omega : p ≤ n)]
    change 4*((n:Int)-p) ≤ 2*(p:Int)*((c2 p:Int)+((n:Int)-p)+1-2*((n:Int)-p))
    rw [show 2*(p:Int)*((c2 p:Int)+((n:Int)-p)+1-2*((n:Int)-p)) =
      (p:Int)*((p:Int)*((p:Int)-1)-2*((n:Int)-p)+2) by rw [← c]; grind]
    exact l
  have dd : 4*p*(n-p) ≤ 2*(p*(p-2))*(c2 p+(n-p)-2*(n-p)) := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ p),
      Int.natCast_sub (by omega : 2*(n-p) ≤ c2 p+(n-p)), Int.natCast_sub (by omega : p ≤ n)]
    change 4*(p:Int)*((n:Int)-p) ≤
      2*((p:Int)*(p-2))*((c2 p:Int)+((n:Int)-p)-2*((n:Int)-p))
    rw [← c] at dp
    grind
  have gg : 4*(n-p)*(p-2)+2*(n-p) ≤ (p+3)*(p-2)+2*(p*(p-2))*(c2 p+(n-p)-2*(n-p)) := by
    have e : 4*(n-p)*(p-2)+2*(n-p) ≤ 4*p*(n-p) := by
      have eq : 4*(n-p)*(p-2)+2*(n-p)+6*(n-p)=4*p*(n-p) := by
        have z : p-2+2=p := by omega
        grind
      omega
    omega
  exact ⟨⟨ld,by omega⟩,⟨dd,gg,by omega⟩,h₀⟩


private theorem cancel_scaled (p d b : Int) (hp : 0 < p) (hd : 0 < d) :
    ((p*b : Int):Rat)/((p*d : Int):Rat) = (b:Rat)/(d:Rat) := by
  have nz := Rat.ne_of_gt (Rat.intCast_pos.mpr hd)
  have np := Rat.ne_of_gt (Rat.intCast_pos.mpr (Int.mul_pos hp hd))
  have eq : ((p*b:Int):Rat) = ((b:Rat)/(d:Rat))*((p*d:Int):Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_mul]
    have e := Rat.div_mul_cancel (a:=(b:Rat)) nz
    calc
      _ = (p:Rat)*(((b:Rat)/(d:Rat))*(d:Rat)) := by rw [e]
      _ = _ := by grind
  rw [eq, Rat.mul_div_cancel np]

theorem val_exact {n : Nat} {i : Entry} (hi : admitted n i) :
    (val n i).value = exactValue n i := by
  by_cases small : n < 145
  · simp [exactValue,small]
  simp only [admitted, ite_eq_right small] at hi
  simp only [exactValue, ite_eq_right small]
  cases i with
  | L p =>
    change Band n p at hi
    obtain ⟨l,_,_⟩ := shortcut (by omega : 145 ≤ n) hi
    unfold Band at hi
    have num := Lbase_int (n:=n) (p:=p) (by omega) (by omega)
    change (Lvalue n p).value = value n (.L p)
    simp only [Lvalue,ite_eq_left l,Nat.add_zero,Fraction.value,num]
    rfl
  | D p =>
    change Band n p at hi
    obtain ⟨_,d,g⟩ := shortcut (by omega : 145 ≤ n) hi
    unfold Band at hi
    have num := Dbase_int (n:=n) (p:=p) (by omega) (by omega)
    have z := Nat.sub_eq_zero_of_le g
    change (Dvalue n p).value = value n (.D p)
    simp only [Dvalue,ite_eq_left d,z,Nat.mul_zero,Nat.add_zero,Fraction.value,num]
    rw [Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ p)]
    rw [cancel_scaled _ _ _ (by omega) (by omega)]
    rfl

/-- A single score program, including every direction correction, for all orders. -/
theorem unified (n : Nat) (hn : 6 ≤ n) :
    let w := win n (K n)
    let s := runner n (K n)
    let d := outside n (K n)
    admitted n w ∧ admitted n s ∧ admitted n (.D d) ∧
    (val n s).value < (val n w).value ∧
    (∀ i, admitted n i → i ≠ w → i ≠ s → (val n i).value < (val n s).value) ∧
    (∀ p, admitted n (.D p) → p ≠ d →
      (val n (.D p)).value < (val n (.D d)).value) := by
  obtain ⟨a,b,c,g,u,v⟩ := all_orders n hn
  refine ⟨a,b,c,?_,?_,?_⟩
  · rw [val_exact a, val_exact b]
    exact g
  · intro i h e f
    rw [val_exact h,val_exact b]
    exact u i h e f
  · intro p h e
    rw [val_exact h,val_exact c]
    exact v p h e

#print axioms unified
end Lollipop.Rank.SmallOrder
