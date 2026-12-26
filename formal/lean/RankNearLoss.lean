import RankNearApply

/-! Numeric margins for additional blocks and nontrivial branchings. -/
namespace Lollipop.Rank.Near
open Graph.PathHit Graph.PathHit.Correction Rank.SmallOrder
set_option maxHeartbeats 2400000

variable {n p : Nat} {h t C m S Q N u j z B L K D : Rat}

/-- Twice the total cycle count is large since at most one core edge is absent. -/
theorem cycle_lower (hn : 240 ≤ N) (hh : 13*N ≤ 25*h) (hl : h*(h-1)-2 ≤ 2*L) :
    268*N^2 < 2000*L := by
  have a := Rat.mul_nonneg (by grind : 0 ≤ 25*h-13*N) (by grind : 0 ≤ 25*h+13*N-25)
  have b := Rat.mul_nonneg (by grind : 0 ≤ N-240) (by grind : 0 ≤ N+240)
  have c := Rat.mul_pos (by grind : 0 < N) (by grind : 0 < 3*N-700)
  grind

/-- Input to the other-block bound for 2 ≤ j ≤ 12. -/
theorem short_block (hn : 240 ≤ N) (hj : 2 ≤ j) (hj' : j ≤ 12)
    (hz : 2*z ≤ j*(j-1)) (l : (N-j)*j*(2*j+1) ≤ 6*B) :
    19*N*(z+1) ≤ 30*B := by
  have e := Rat.mul_nonneg (by grind : 0 ≤ N-20*j)
    (Rat.mul_nonneg (by grind : 0 ≤ j) (by grind : 0 ≤ 2*j+1))
  have f := Rat.mul_nonneg (by grind : 0 ≤ N) (show 0 ≤ j*(2*j+1)-4*(z+1) by grind)
  grind

/-- The bound S₁₃/2 suffices for j ≥ 13 once z ≤ 23. -/
theorem long_block (hn : 240 ≤ N) (hz : z ≤ 23)
    (l : 13*14*(3*N-24) ≤ 12*B) : 19*N*(z+1) ≤ 30*B := by
  have e := Rat.mul_nonneg (by grind : 0 ≤ N) (by grind : 0 ≤ 23-z)
  grind

theorem secondary_loss (hn : 240 ≤ N) (hz : 0 ≤ z) (hc : 268*N^2 < 2000*L)
    (hb : 19*N*(z+1) ≤ 30*B) : 169*(z+1)*N^3 ≤ 2000*L*B := by
  have e := Rat.mul_pos (by grind : 0 < N) (by grind : 0 < z+1)
  have f := Rat.mul_lt_mul_of_pos_right hc (show 0 < B by grind)
  have g := Rat.mul_le_mul_of_nonneg_left hb (Comparison.square N)
  have q := Rat.mul_pos (Rat.pow_pos (n:=3) (by grind : 0 < N)) (by grind : 0 < z+1)
  grind

theorem exterior_gain (a : Comparison.Near h t C m S) (e : N=h+t)
    (hu : 25*t ≤ 12*N) (hk : K+t*D ≤ 3*N) (pu : 0 ≤ u) :
    2000*u*(S+K+t*D) ≤ 160*u*N^3 := by
  have h₁ := a.size
  have h₂ := a.lower
  have h₃ := tail_upper a e hu
  have q := Rat.mul_nonneg (show 0 ≤ N-240 by grind) (show 0 ≤ N+240 by grind)
  have f := Rat.mul_pos (by grind : 0 < N) (by grind : 0 < N^2-6000)
  have b := Rat.mul_le_mul_of_nonneg_left (by grind : 2000*(S+K+t*D) ≤ 160*N^3) pu
  grind

/-- The sum over all other blocks keeps at least one extra unit of loss.
    V is the one-block envelope with no exterior cycles. -/
theorem exterior_exclusion {V H : Rat} (hn : 240 ≤ N) (pu : 0 ≤ u)
    (gain : 2000*u*(S+K+t*D) ≤ 160*u*N^3)
    (budget : 1000*H ≤ 1000*V + 2000*u*(S+K+t*D)-169*(u+1)*N^3)
    (gap : 1000*(V-threshold n) < 169*N^3) : H < threshold n := by
  have q := Rat.mul_nonneg pu (Rat.pow_nonneg (n:=3) (show 0 ≤ N by grind))
  grind

theorem clique_gap (a : Data n p h t C m S Q) (e : N=h+t) (hu : 25*t ≤ 12*N)
    (hd : (h+1)*D=2*h) :
    1000*(2*m*(S+h+t*D)-Q-h*(C+t*h)-threshold n) < 169*N^3 := by
  have b := benchmark a
  have bound := Comparison.clique_gap a.near hd e
  have q := tail_upper a.near e hu
  have pn := a.near.size
  have lo := a.near.lower
  have pos := Rat.pow_pos (n:=3) (show 0 < N by grind)
  grind

theorem deleted_gap (a : Data n p h t C m S Q) (e : N=h+t)
    (hk : (h-1)*(K-h) ≤ 2) (hd : (h-1)*D ≤ 2*h) :
    1000*(2*(m-1)*(S+K+t*D)-Q-(h-1)*(C+t*h)-threshold n) < 169*N^3 := by
  have b := benchmark a
  have hp := a.near.size
  have he := a.near.edges
  have ht := a.near.lower
  have hc := a.near.clique
  have sq := Comparison.square h
  have cap := small_deficit_budget (K:=K) (A:=1) a.near (by decide) (by decide)
    (by grind) (by grind) hd
  have f := Rat.mul_pos (Rat.pow_pos (n:=2) (by grind : 0 < N)) (show 0 < 169*N-13000 by grind)
  have g := Rat.mul_nonneg (show 0 ≤ N-h by grind) (show 0 ≤ N+h by grind)
  grind

/-- Price of one unit of a branch merge, including the worst cross-root bonus. -/
theorem branch_cost {r s : Rat} (hn : 240 ≤ N) (hc : 268*N^2 < 1000*r)
    (hb : 143*B ≤ 2*(N+1)*N+1716) (hs : 25*s ≤ 12*N) :
    130*N^3 < 1000*(r*(N-s)-B) ∧
    260*N^3 < 1000*(r*(N-2)-B) := by
  have u := Rat.mul_lt_mul_of_pos_right hc (by grind : 0 < N-s)
  have v := Rat.mul_lt_mul_of_pos_right hc (by grind : 0 < N-2)
  have q := Rat.mul_nonneg (Comparison.square N) (show 0 ≤ 12*N-25*s by grind)
  have x := Rat.mul_nonneg (Comparison.square N) (show 0 ≤ N-240 by grind)
  have y := Rat.mul_nonneg (show 0 ≤ N by grind) (show 0 ≤ N-240 by grind)
  grind

/-- A clique model cannot exceed the actual deletion benchmark by 2S. -/
theorem clique_benchmark (a : Data n p h t C m S Q) :
    actual n (.L p) < threshold n + 2*S := by
  obtain ⟨hn,hp,ht,hv⟩ := band a
  have hb := benchmark a
  have h₀ := a.near.size
  have h₁ := a.near.lower
  have h₂ := a.near.upper
  have h₃ := a.core
  have h₄ := a.size
  have hv' : admitted n (.L p) := by
    simp only [admitted,ite_eq_right (by omega : ¬n<145),entry,Valid] at hv ⊢
    exact hv
  have eq : actual n (.L p) = value n (.L p) := by
    rw [actual_eq (legal hv'),val_exact hv']
    simp only [exactValue,ite_eq_right (by omega : ¬n<145),entry]
  have cmp : actual n (.D p) ≤ threshold n := by
    unfold threshold
    by_cases e : p = outside n (Rank.SmallOrder.K n)
    · rw [e]; grind
    exact Rat.le_of_lt ((actual_ranking n (by omega)).2.2.2.2.2 p hv e)
  have eq' : actual n (.D p) = value n (.D p) := by
    rw [actual_eq (legal hv),val_exact hv]
    simp only [exactValue,ite_eq_right (by omega : ¬n<145),entry]
  rw [eq'] at cmp
  have z := scaled_rank (n:=n) (x:=.L p) (show 0 < (p:Int) by omega)
  have w := scaled_rank (n:=n) (x:=.D p) (show 0 < (p:Int)-2 by omega)
  simp only [Rank.score,Rank.Score.num,Rank.W,Rank.Z,Rank.deleted,sum6,Rat.intCast_add,
    Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] at z w
  have pp : 0 < (p:Rat) := by grind
  have pp' : 0 < (p:Rat)-2 := by grind
  have i : 6*value n (.L p) < ((shifted n p:Int):Rat) := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pp)
    grind
  have path := a.near.path
  have u : ((n:Rat)-p)*((n:Rat)-p+1)*(3*(n:Rat)-2*((n:Rat)-p)-1)=6*S := by
    rw [h₄,h₃,show h+1+t-(h+1)=t by grind]
    grind
  rw [u] at w
  have v : ((shifted n p:Int):Rat)-2*(6*S) < 6*value n (.D p) := by
    have k := Rat.mul_pos pp' (Rat.mul_pos pp (by grind : 0 < (n:Rat)-p))
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pp')
    grind
  grind

theorem branch_exclusion {H : Rat} (a : Data n p h t C m S Q) (e : N=h+t)
    (hu : 25*t ≤ 12*N)
    (loss : 1000*H ≤ 1000*actual n (.L p)-260*N^3) : H < threshold n := by
  have x := clique_benchmark a
  have y := tail_upper a.near e hu
  have h₀ := a.near.size
  have h₁ := a.near.lower
  have z := Rat.pow_pos (n:=3) (show 0 < N by grind)
  grind

#print axioms secondary_loss
#print axioms exterior_exclusion
#print axioms branch_cost
#print axioms branch_exclusion
end Lollipop.Rank.Near
