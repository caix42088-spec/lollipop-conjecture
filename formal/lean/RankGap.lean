import RankGraphScore

/-! Uniform quantitative version of the n^3 leading term in §8.
    We bound every rational point in a certified root interval, avoiding
    any assumption of a rational solution to 5a²=1+a. -/
namespace Lollipop.Rank.Gap
open SmallOrder Graph.PathHit Graph.PathHit.Correction
set_option maxHeartbeats 2100000

def cubic (n p : Rat) := (n-p)^2*(n+2*p)
def coefficient (x : Rat) := (1-x)^2*(1+2*x)/3
noncomputable def gap (n : Nat) :=
  actual n (win n (K n))-actual n (.D (outside n (K n)))

private theorem error {n : Int} {c : Candidate} (h : Small (score n c)) :
    -25 < 6*value n c-((score n c).main:Rat) ∧
      6*value n c-((score n c).main:Rat) < 25 := by
  have e := scaled_rank h.1
  have a := Rat.intCast_lt_intCast.mpr h.2.1
  have b := Rat.intCast_lt_intCast.mpr h.2.2
  have d := Rat.intCast_pos.mpr h.1
  unfold Score.num at e
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_ofNat] at a b e
  constructor <;> apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt d) <;> grind

theorem same_size {n p : Nat} (hn : 145 ≤ n) (hp : Band n p) :
    let δ := actual n (.L p)-actual n (.D p)
    2*cubic n p-2*((n:Rat)-p)-50 < 6*δ ∧ 6*δ < 2*cubic n p-2*((n:Rat)-p)+50 := by
  have hL : admitted n (.L p) := by
    simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Valid]
    exact hp
  have hD : admitted n (.D p) := by
    simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Valid]
    exact hp
  have l := error (c:=.L p) (n:=n) (Z_small (by omega) hp)
  have d := error (c:=.D p) (n:=n) (W_small (by omega) hp)
  simp only [score,Z,W,deleted,sum6,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,
    Rat.intCast_natCast,Rat.intCast_ofNat] at l d
  dsimp only
  rw [actual_eq (legal hL),actual_eq (legal hD),val_exact hL,val_exact hD]
  simp only [exactValue,ite_eq_right (by omega : ¬n < 145),entry,cubic]
  grind

private theorem nearby {n a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (delta : b ≤ a+1) :
    cubic n b ≤ cubic n a ∧ cubic n a ≤ cubic n b+6*n^2 := by
  let c := a*(n-a)+b*(n-b)
  let d := a*(n-b)+b*(n-a)
  have pn : 0 ≤ n := by grind
  have pa := Rat.mul_nonneg ha (show 0 ≤ n-a by grind)
  have pb := Rat.mul_nonneg (by grind : 0 ≤ b) (show 0 ≤ n-b by grind)
  have pc := Rat.mul_nonneg ha (show 0 ≤ n-b by grind)
  have pd := Rat.mul_nonneg (by grind : 0 ≤ b) (show 0 ≤ n-a by grind)
  have q := Rat.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ b by grind)
  have sa := Rat.pow_nonneg (n:=2) ha
  have sb := Rat.pow_nonneg (n:=2) (by grind : 0 ≤ b)
  have a' := Rat.mul_le_mul_of_nonneg_left (show a ≤ n by grind) pn
  have b' := Rat.mul_le_mul_of_nonneg_left hb pn
  have low : 0 ≤ 2*c+d := by unfold c d; grind
  have high : 2*c+d ≤ 6*n^2 := by unfold c d; grind
  have x := Rat.mul_nonneg (show 0 ≤ b-a by grind) low
  have y := Rat.mul_nonneg (show 0 ≤ 1-(b-a) by grind) low
  have id : cubic n a-cubic n b=(b-a)*(2*c+d) := by unfold cubic c d; grind
  grind

private theorem champion_ge {n : Nat} (hn : 6 ≤ n) {i : Entry} (hi : admitted n i) :
    actual n i ≤ actual n (win n (K n)) := by
  obtain ⟨_,_,_,top,h,_⟩ := actual_ranking n hn
  by_cases w : i=win n (K n)
  · rw [w]; exact Rat.le_refl
  by_cases s : i=runner n (K n)
  · rw [s]; exact Rat.le_of_lt top
  have f := h i hi w s
  grind

private theorem sandwich (n : Nat) (hn : 145 ≤ n) :
    ∃ p q : Nat, Band n p ∧ Band n q ∧
      K n ≤ p ∧ p ≤ K n+1 ∧ K n ≤ q ∧ q ≤ K n+1 ∧
      actual n (.L p)-actual n (.D p) ≤ gap n ∧
      gap n ≤ actual n (.L q)-actual n (.D q) := by
  let p := outside n (K n)
  let q := if 3*K n-3 ≤ R n (K n) then K n+1 else K n
  have hw : win n (K n) = .L q := rfl
  obtain ⟨a,_,b,_,_,d⟩ := actual_ranking n (by omega)
  rw [hw] at a
  simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Valid] at a b
  have hl : admitted n (.L p) := by
    simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Valid]
    exact b
  have hd : admitted n (.D q) := by
    simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Valid]
    exact a
  have h := champion_ge (by omega : 6 ≤ n) hl
  have u : actual n (.D q) ≤ actual n (.D p) := by
    by_cases e : q=p
    · rw [e];exact Rat.le_refl
    exact Rat.le_of_lt (d _ hd e)
  refine ⟨p,q,b,a,?_,?_,?_,?_,?_,?_⟩
  · unfold p outside; split <;> omega
  · unfold p outside; split <;> omega
  · unfold q; split <;> omega
  · unfold q; split <;> omega
  · unfold gap; unfold p at *; grind
  · unfold gap; rw [hw]; unfold p at u; grind


/-- The normalized polynomial coefficient over the full one-integer window.
    The constant 3 is independent of n and of the choices of the two winners. -/
theorem uniform (n : Nat) (hn : 145 ≤ n) (x : Rat)
    (lo : (K n:Rat) ≤ (n:Rat)*x) (hi : (n:Rat)*x ≤ (K n:Rat)+1) :
    -3*(n:Rat)^2 < gap n-coefficient x*(n:Rat)^3 ∧
      gap n-coefficient x*(n:Rat)^3 < 3*(n:Rat)^2 := by
  obtain ⟨p,q,hp,hq,l₁,l₂,u₁,u₂,a,b⟩ := sandwich n hn
  obtain ⟨low,_⟩ := same_size hn hp
  obtain ⟨_,high⟩ := same_size hn hq
  have p₁ := le_cast l₁
  have p₂ := le_cast l₂
  have q₁ := le_cast u₁
  have q₂ := le_cast u₂
  unfold Band at hp hq
  have p₃ := le_cast (show p ≤ n by omega)
  have q₃ := le_cast (show q ≤ n by omega)
  have k₀ := Rat.natCast_nonneg (a:=K n)
  have k₁ := le_cast (show K n+1 ≤ n by omega)
  have l := nearby k₀ p₁ p₃ (by grind)
  have u := nearby k₀ q₁ q₃ (by grind)
  have r := nearby (n:=n) k₀ lo (by grind) hi
  have h := le_cast hn
  have z := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (by grind : 0 ≤ (n:Rat)-145)
  have id : cubic n ((n:Rat)*x) = 3*(coefficient x*(n:Rat)^3) := by
    unfold cubic coefficient
    grind
  grind

def lower (n : Nat) : Rat := (K n:Rat)/(n:Rat)
def upper (n : Nat) : Rat := ((K n:Rat)+1)/(n:Rat)

private theorem endpoints (n : Nat) (hn : 145 ≤ n) :
    (n:Rat)*lower n = K n ∧ (n:Rat)*upper n = (K n:Rat)+1 := by
  have pos := Rat.natCast_pos.mpr (show 0 < n by omega)
  unfold lower upper
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos),
    Rat.mul_comm (n:Rat),Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact ⟨rfl,rfl⟩

/-- These inequalities certify that a=(1+sqrt(21))/10 lies between
    the two nonnegative rational bounds whose difference is exactly 1/n. -/
theorem bracket (n : Nat) (hn : 145 ≤ n) :
    0 ≤ lower n ∧ lower n < upper n ∧ upper n-lower n=1/(n:Rat) ∧
    0 ≤ 1+lower n-5*(lower n)^2 ∧ 1+upper n-5*(upper n)^2 < 0 := by
  obtain ⟨p,q⟩ := endpoints n hn
  have pn := Rat.natCast_pos.mpr (show 0 < n by omega)
  have p₂ := Rat.pow_pos (n:=2) pn
  have nn := Rat.natCast_nonneg (a:=K n)
  obtain ⟨_,_,a,b⟩ := pivot_bounds (n:=(n:Int)) (by omega)
  rw [← K_pivot] at a b
  have l := Rat.intCast_nonneg.mpr a
  have u := Rat.intCast_lt_intCast.mpr b
  unfold r at l u
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,
    Rat.intCast_natCast] at l u
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_left _ pn; grind
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pn); grind
  · unfold upper lower
    rw [Rat.div_def,Rat.div_def,Rat.div_def]
    grind
  · apply Rat.le_of_mul_le_mul_left _ p₂
    rw [show (n:Rat)^2*(1+lower n-5*(lower n)^2) =
        (n:Rat)^2+(n:Rat)*((n:Rat)*lower n)-5*((n:Rat)*lower n)^2 by grind,p]
    grind
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt p₂)
    rw [show (n:Rat)^2*(1+upper n-5*(upper n)^2) =
        (n:Rat)^2+(n:Rat)*((n:Rat)*upper n)-5*((n:Rat)*upper n)^2 by grind,q]
    grind

theorem gap_estimate (n : Nat) (hn : 145 ≤ n) (x : Rat)
    (lo : lower n ≤ x) (hi : x ≤ upper n) :
    -3*(n:Rat)^2 < gap n-coefficient x*(n:Rat)^3 ∧
      gap n-coefficient x*(n:Rat)^3 < 3*(n:Rat)^2 := by
  obtain ⟨p,q⟩ := endpoints n hn
  have a := Rat.mul_le_mul_of_nonneg_left lo (Rat.natCast_nonneg (a:=n))
  have b := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a:=n))
  exact uniform n hn x (by grind) (by grind)


/-- An explicit O(1/n) estimate after normalization by n^3, using only
    the executable lower endpoint. -/
theorem normalized (n : Nat) (hn : 145 ≤ n) :
    -3/(n:Rat) < gap n/(n:Rat)^3-coefficient (lower n) ∧
      gap n/(n:Rat)^3-coefficient (lower n) < 3/(n:Rat) := by
  have g := gap_estimate n hn (lower n) Rat.le_refl (Rat.le_of_lt (bracket n hn).2.1)
  have pn := Rat.natCast_pos.mpr (show 0 < n by omega)
  have p₃ := Rat.pow_pos (n:=3) pn
  have h := Rat.div_mul_cancel (a:=gap n) (Rat.ne_of_gt p₃)
  have l : (-3/(n:Rat))*(n:Rat)^3 = -3*(n:Rat)^2 := by
    rw [show (n:Rat)^3=(n:Rat)*(n:Rat)^2 by grind,← Rat.mul_assoc,
        Rat.div_mul_cancel (Rat.ne_of_gt pn)]
  have u : (3/(n:Rat))*(n:Rat)^3 = 3*(n:Rat)^2 := by
    rw [show (n:Rat)^3=(n:Rat)*(n:Rat)^2 by grind,← Rat.mul_assoc,
        Rat.div_mul_cancel (Rat.ne_of_gt pn)]
  constructor <;> apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p₃) <;> grind

#print axioms bracket
#print axioms gap_estimate
#print axioms normalized
end Lollipop.Rank.Gap
