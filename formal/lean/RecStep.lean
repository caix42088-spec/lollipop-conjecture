import RecTest
namespace Lollipop.RecSpec
set_option maxHeartbeats 2100000

theorem decode_unit (x : Nat) : 10000*unit x=x := by
  unfold unit
  rw [Rat.mul_comm,Rat.div_mul_cancel (by decide : (10000:Rat) ≠ 0)]

private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl
private theorem cast_min (a b : Int) : ((min a b:Int):Rat) = min (a:Rat) (b:Rat) := by
  simp only [Int.min_def,Rat.min_def,Rat.intCast_le_intCast]; split <;> rfl

variable {h A d : Nat} {u v : Box} {w : Witness} {K D M row : Rat}

private theorem m_limit (hh : 2 ≤ h) (hd : 2 ≤ d)
    (f : Step h A d u.decode K D M row)
    (ok : mTest h A d u.m w.m w.i w.z = true) :
    10000*M ≤ w.m := by
  unfold mTest at ok
  dsimp only at ok
  have g := of_decide_eq_true ok
  simp only [← Rat.intCast_lt_intCast,← Rat.intCast_le_intCast] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,cast_min,
    cast_max,Rat.intCast_ofNat] at g
  have h₂ := Rat.natCast_le_natCast.mpr hh
  have d₂ := Rat.natCast_le_natCast.mpr hd
  have ph : 0 < (h:Rat) := by grind
  have pd : 0 < (d:Rat) := by grind
  rcases g with c|⟨pos,c⟩|c|c|⟨pos,c⟩|⟨few,pos,c⟩
  · have := f.cycleM; grind
  · have := f.dense
    apply Rat.le_of_mul_le_mul_left _ pos
    grind
  · have := f.chord
    apply Rat.le_of_mul_le_mul_left _ ph
    grind
  · have b := f.diam
    simp only [Box.decode] at b
    have := decode_unit u.m
    rw [← decode_unit u.m] at c
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pd ph)
    grind
  · have a := (f.spec pos).2.2
    unfold gap at a
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pos (by grind : 0 < (h:Rat)+1))
    grind
  · have a := f.flex w.i w.z few pos
    apply Rat.le_of_mul_le_mul_left _ pos
    grind

private theorem r_limit (hh : 2 ≤ h) (hd : 2 ≤ d) (dh : d ≤ h)
    (f : Step h A d u.decode K D M row)
    (ml : 10000*M ≤ w.m)
    (ok : rTest h d u.k u.m w.m w.r = true) :
    10000*row ≤ w.r := by
  unfold rTest at ok
  have g := of_decide_eq_true ok
  simp only [← Rat.intCast_le_intCast] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
    Rat.intCast_ofNat] at g
  have h₂ := Rat.natCast_le_natCast.mpr hh
  have d₂ := Rat.natCast_le_natCast.mpr hd
  have le := Rat.natCast_le_natCast.mpr dh
  rcases g with a|a|a
  · have := Rat.mul_le_mul_of_nonneg_left ml (Rat.natCast_nonneg (a:=h))
    have b := f.rowM; grind
  · have := Rat.mul_le_mul_of_nonneg_left ml (by grind : 0 ≤ (h:Rat)-d)
    have b := f.rowEdge; grind
  · rw [← decode_unit u.k,← decode_unit u.m] at a
    have b := f.rowK
    simp only [Box.decode] at b
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (by grind : 0 < (h:Rat)) (by grind : 0 < (d:Rat)))
    grind

private theorem k_limit (f : Step h A d u.decode K D M row) (ml : 10000*M ≤ w.m)
    (rl : 10000*row ≤ w.r) (ok : kTest h A u.k w.m w.r v.k = true) :
    K ≤ v.decode.K := by
  unfold kTest at ok
  have g := of_decide_eq_true ok
  simp only [← Rat.intCast_le_intCast] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_ofNat] at g
  have t := decode_unit v.k
  simp only [Box.decode]
  rcases g with a|a|a
  · have := f.cycleK; grind
  · have b := f.kir; simp only [Box.decode] at b
    have := decode_unit u.k
    grind
  · have := Rat.mul_le_mul_of_nonneg_left ml (Rat.natCast_nonneg (a:=A))
    have b := f.capK; grind

private theorem d_limit (f : Step h A d u.decode K D M row) (ml : 10000*M ≤ w.m)
    (rl : 10000*row ≤ w.r) (ok : dTest h A d u.d w.m w.r v.d = true) :
    D ≤ v.decode.D := by
  unfold dTest at ok
  dsimp only at ok
  have g := of_decide_eq_true ok
  simp only [← Rat.intCast_lt_intCast,← Rat.intCast_le_intCast] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
    cast_max,Rat.intCast_ofNat] at g
  have t := decode_unit v.d
  simp only [Box.decode]
  rcases g with a|a|a|⟨p,a⟩
  · have := f.cycleD; grind
  · have := Rat.mul_le_mul_of_nonneg_left ml (Rat.natCast_nonneg (a:=h))
    have b := f.capD; grind
  · have b := f.dist; simp only [Box.decode] at b
    have := decode_unit u.d
    rw [Rat.max_def] at b
    split at b <;> grind
  · have g := (f.spec p).2.1
    unfold gap at g
    rw [← t] at a
    have hn := Rat.natCast_nonneg (a:=h)
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p (by grind : 0 < (h:Rat)+1))
    grind

theorem step_sound (hh : 2 ≤ h) (hd : 2 ≤ d) (dh : d ≤ h)
    (f : Step h A d u.decode K D M row) (ok : stepTest h A d u v w = true) :
    Covers v.decode K D M := by
  simp only [stepTest,Bool.and_eq_true] at ok
  have ml := m_limit (w:=w) hh hd f ok.1.1.1.2
  have mc := Rat.natCast_le_natCast.mpr (of_decide_eq_true ok.1.1.1.1)
  have rl := r_limit hh hd dh f ml ok.1.1.2
  exact ⟨k_limit f ml rl ok.1.2,d_limit f ml rl ok.2,
    by simp only [Box.decode]; have := decode_unit v.m; grind⟩
#print axioms step_sound
end Lollipop.RecSpec