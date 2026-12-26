import RankBase

namespace Lollipop.Rank
set_option maxHeartbeats 1600000

local macro "zpos" : tactic =>
  `(tactic| (repeat first | omega | apply Int.mul_nonneg | apply Int.pow_nonneg | apply Int.add_nonneg))

private theorem Z_up_margin {p t u : Int} (hp : 73 ≤ p) (hl : p ≤ 2*t) (hu : t ≤ p)
    (h : -3 ≤ u) : 50 ≤ 2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12 := by
  have pos : 0 ≤ 2*t*(p-1)*(u+3) + 2*p*(p-t) + p*(p-9) := by zpos
  have id : 2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12 =
      2*t*(p-1)*(u+3) + 2*p*(p-t) + p*(p-9) + 8*t-12 := by grind
  omega

private theorem Z_down_margin {p t u : Int} (hp : 73 ≤ p) (hl : p ≤ 2*t)
    (h : u ≤ -5) : 2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12 ≤ -50 := by
  have pos : 0 ≤ 2*t*(p-1)*(-u-5) + 3*(p-2)*(2*t-p) := by zpos
  have id : -(2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12) =
      2*t*(p-1)*(-u-5) + 3*(p-2)*(2*t-p) + 3*p+12 := by grind
  omega

private theorem W_up_margin {p t u : Int} (hp : 73 ≤ p) (hl : p ≤ 2*t) (hu : t ≤ p)
    (h : -9 ≤ u) :
    50 ≤ 2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12+6*(2*p*t+t-p-1) := by
  have pos : 0 ≤ 2*t*(p-1)*(u+9) + 2*p*(p-t) + p*(p-15) := by zpos
  have id : 2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12+6*(2*p*t+t-p-1) =
      2*t*(p-1)*(u+9) + 2*p*(p-t) + p*(p-15) + 26*t-18 := by grind
  omega

private theorem W_down_margin {p t u : Int} (hp : 73 ≤ p) (hl : p ≤ 2*t)
    (h : u ≤ -11) :
    2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12+6*(2*p*t+t-p-1) ≤ -18 := by
  have pos : 0 ≤ 2*t*(p-1)*(-u-11) + 3*(p-5)*(2*t-p) := by zpos
  have id : -(2*t*(p-1)*u+3*p^2+4*p*t-9*p+2*t-12+6*(2*p*t+t-p-1)) =
      2*t*(p-1)*(-u-11) + 3*(p-5)*(2*t-p) + 18 := by grind
  omega

variable {n p : Int}

theorem Z_up (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p+1))
    (h : 3*p-3 ≤ r n p) : Below (Z n p) (Z n (p+1)) := by
  apply by_margin (Z_small hn hp) (Z_small hn hq)
  unfold Band at hp
  have g : 50 ≤ G n p := Z_up_margin (p:=p) (t:=n-p) (u:=r n p-3*p)
    (by omega) (by omega) (by omega) (by omega)
  have e := ii_Z n p
  omega

theorem Z_down (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p+1))
    (h : r n p < 3*p-3) : Below (Z n (p+1)) (Z n p) := by
  apply by_margin (Z_small hn hq) (Z_small hn hp)
  unfold Band at hp
  have ex := (exclude_steps n p).1
  have g : G n p ≤ -50 := Z_down_margin (p:=p) (t:=n-p) (u:=r n p-3*p)
    (by omega) (by omega) (by omega)
  have e := ii_Z n p
  omega

theorem W_up (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p+1))
    (h : 3*p-9 ≤ r n p) : Below (W n p) (W n (p+1)) := by
  apply by_margin (W_small hn hp) (W_small hn hq)
  unfold Band at hp
  have g := W_up_margin (p:=p) (t:=n-p) (u:=r n p-3*p)
    (by omega) (by omega) (by omega) (by omega)
  have e := ii_W n p
  unfold G at e
  dsimp at e
  omega

theorem W_down (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p+1))
    (h : r n p < 3*p-9) : Below (W n (p+1)) (W n p) := by
  have a := W_small hn hq
  have b := W_small hn hp
  unfold Band at hp
  have ex := (exclude_steps n p).2
  have g := W_down_margin (p:=p) (t:=n-p) (u:=r n p-3*p)
    (by omega) (by omega) (by omega)
  have e := ii_W n p
  unfold G at e
  dsimp at e
  have hm : (W n (p+1)).main + 18 ≤ (W n p).main := by omega
  have hr : 12*(W n p).den ≤ (W n p).rem := by unfold W; dsimp; omega
  have hx := Int.mul_lt_mul_of_pos_right a.2.2 b.1
  have hy := Int.mul_le_mul_of_nonneg_right hr (Int.le_of_lt a.1)
  have hh := Int.mul_le_mul_of_nonneg_right hm
    (Int.mul_nonneg (Int.le_of_lt a.1) (Int.le_of_lt b.1))
  have hd := Int.mul_pos a.1 b.1
  unfold Below Score.num
  grind

theorem deletion_loss (hn : 145 ≤ n) (hp : Band n p) : Below (W n p) (Z n p) := by
  apply by_margin (W_small hn hp) (Z_small hn hp)
  unfold Band at hp
  have id : (Z n p).main - (W n p).main =
      2*(n-p)*(3*p*(n-p)+(n-p)^2-2) + 2*(n-p) := by
    unfold Z W deleted sum6
    dsimp
    grind
  have pt : 0 ≤ 3*(p-1)*(n-p) := by zpos
  have e : 3*p*(n-p) = 3*(p-1)*(n-p)+3*(n-p) := by grind
  have sq := Int.sq_nonneg (n-p)
  have pos : 0 ≤ 2*(n-p)*(3*p*(n-p)+(n-p)^2-2) := by zpos
  omega

/-- The two directions of (III). -/
theorem right_Z (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p+1))
    (h : -5 ≤ r n p) : Below (W n p) (Z n (p+1)) := by
  apply by_margin (W_small hn hp) (Z_small hn hq)
  unfold Band at hp
  have pos : 0 ≤ 2*p*(n-p)*(r n p+5)+3*p*(p-4) := by zpos
  have id : -( -2*p*(n-p)*(r n p+5)-3*p^2+9*p+12) =
    2*p*(n-p)*(r n p+5)+3*p*(p-4)+3*p-12 := by grind
  have e := iii n p
  omega

theorem right_W (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p+1))
    (ht : 3*p ≤ 4*(n-p)) (h : r n p < -5) : Below (Z n (p+1)) (W n p) := by
  apply by_margin (Z_small hn hq) (W_small hn hp)
  unfold Band at hp
  have ex := exclude_six n p
  have pos : 0 ≤ 2*p*(n-p)*(-r n p-7)+p*(4*(n-p)-3*p) := by zpos
  have id : -2*p*(n-p)*(r n p+5)-3*p^2+9*p+12 =
    2*p*(n-p)*(-r n p-7)+p*(4*(n-p)-3*p)+9*p+12 := by grind
  have e := iii n p
  omega

/-- (IV) also compares W_k to Z_{k−1}, using only t ≤ p. -/
theorem left_W (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p-1))
    (h : -1 ≤ V n p) : Below (Z n (p-1)) (W n p) := by
  apply by_margin (Z_small hn hq) (W_small hn hp)
  unfold Band at hp
  have pos : 0 ≤ 2*(n-p+1)*(p-3)*(V n p+1)+p*(p-23)+2*p*(p-(n-p)) := by zpos
  have id : 2*(n-p+1)*(p-3)*V n p+3*p^2-21*p+6*(n-p)+6 =
    2*(n-p+1)*(p-3)*(V n p+1)+p*(p-23)+2*p*(p-(n-p))+12*(n-p)+12 := by grind
  have e := iv n p
  omega

theorem left_Z (hn : 145 ≤ n) (hp : Band n p) (hq : Band n (p-1))
    (ht : 3*p ≤ 4*(n-p)) (h : V n p < -1) : Below (W n p) (Z n (p-1)) := by
  apply by_margin (W_small hn hp) (Z_small hn hq)
  unfold Band at hp
  have pos : 0 ≤ 2*(n-p+1)*(p-3)*(-V n p-2)+(p-5)*(4*(n-p)-3*p) := by zpos
  have id : -(2*(n-p+1)*(p-3)*V n p+3*p^2-21*p+6*(n-p)+6) =
    2*(n-p+1)*(p-3)*(-V n p-2)+(p-5)*(4*(n-p)-3*p)+10*p+2*(n-p)-18 := by grind
  have e := iv n p
  omega

/-- A rational enclosure strong enough for the whole four-point window. -/
theorem window {k : Int} (hn : 145 ≤ n) (hk : 0 ≤ k)
    (h₀ : 0 ≤ r n k) (h₁ : r n (k+1) < 0) :
    Band n (k-1) ∧ Band n k ∧ Band n (k+1) ∧ Band n (k+2) ∧
    3*(k+1) ≤ 4*(n-(k+1)) := by
  have hi : 5*n < 9*(k+1) := by
    apply Classical.byContradiction
    intro h
    have pos : 0 ≤ (5*n-9*(k+1))*(5*n+14*(k+1))+(k+1)^2 := by zpos
    have id : 25*r n (k+1) =
      (5*n-9*(k+1))*(5*n+14*(k+1))+(k+1)^2 := by unfold r; grind
    omega
  have lo : 89*k < 50*n := by
    apply Classical.byContradiction
    intro h
    have pos : 0 ≤ (89*k-50*n)*(50*n+139*k) + 129*k*(k-1) := by zpos
    have id : -(2500*r n k) =
      (89*k-50*n)*(50*n+139*k) + 129*k*(k-1) + 129*k := by unfold r; grind
    omega
  unfold Band
  omega

end Lollipop.Rank
