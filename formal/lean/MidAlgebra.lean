import MidTest
import Exterior

namespace Lollipop.Medium
set_option maxHeartbeats 2600000

variable {N h A r L P Y S₀ T₀ H Z B Y₀ e v s a b y : Rat}

/-- Everything is scaled by 12y. P,Y are from the selected block.
    B,Y₀ relax it on a range of missing-edge counts. -/
structure Bound (N r L P Y S₀ T₀ H Z B Y₀ e : Rat) : Prop where
  nn : 0 ≤ N
  rp : 0 < r
  lr : r ≤ L
  er : 2*r ≤ e
  lp : B ≤ P
  yp : Y ≤ Y₀
  sh : B ≤ S₀
  weak : Y ≤ 2*N*P
  bp : 0 < B
  target : Z ≤ H
  witness : r*H ≤ r*(2*(N+L)*S₀-T₀)-L*(2*(N+L)*P-Y)

theorem Bound.shift (c : Bound N r L P Y S₀ T₀ H Z B Y₀ e)
    (ve : v=(2*N+e)*(S₀-B)-T₀-Z+Y₀)
    (se : s=2*e*S₀-(4*e+4*N)*B+2*Y₀) :
    ∃ j, 0 ≤ j ∧ 2*L-e ≤ j ∧ 0 ≤ 2*e*v+s*j-2*B*j^2 := by
  obtain ⟨nn,rp,lr,er,lp,yp,sh,weak,bp,target,wit⟩ := c
  have pp : 0 ≤ P := by grind
  have ep : 0 < e := by grind
  have ln : 0 ≤ L := by grind
  have dp := Rat.mul_nonneg ln pp
  have neg : 0 ≤ 2*(N+L)*P-Y := by grind
  have le : 2*(N+L)*B-Y₀ ≤ 2*(N+L)*P-Y := by
    have := Rat.mul_le_mul_of_nonneg_left lp (by grind : 0 ≤ N+L)
    grind
  have := Rat.mul_le_mul_of_nonneg_left target (Rat.le_of_lt rp)
  by_cases gt : 2*L ≤ e
  · have q := Rat.mul_le_mul_of_nonneg_left lr neg
    have i : Z ≤ 2*(N+L)*S₀-T₀-(2*(N+L)*P-Y) := by
      apply Rat.le_of_mul_le_mul_left _ rp
      grind
    have := Rat.mul_le_mul_of_nonneg_right gt (by grind : 0 ≤ S₀-B)
    have := Rat.mul_nonneg (Rat.le_of_lt ep) (show 0 ≤ v by grind)
    exact ⟨0,by grind,by grind,by grind⟩
  have f := Rat.mul_le_mul_of_nonneg_left le ln
  have q := Rat.mul_le_mul_of_nonneg_left er neg
  have i : e*Z ≤ e*(2*(N+L)*S₀-T₀)-2*L*(2*(N+L)*B-Y₀) := by
    apply Rat.le_of_mul_le_mul_left _ rp
    have := Rat.mul_le_mul_of_nonneg_left wit (Rat.le_of_lt ep)
    have := Rat.mul_le_mul_of_nonneg_left q ln
    have := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt rp)
    have := Rat.mul_le_mul_of_nonneg_left target
      (Rat.mul_nonneg (Rat.le_of_lt rp) (Rat.le_of_lt ep))
    grind
  refine ⟨2*L-e,by grind,by grind,?_⟩
  rw [ve,se]
  grind

def Checks (N h a b y e B v s : Rat) : Prop :=
  0<B ∧ (16*B*e*v+(max 0 s)^2 < 0 ∨
    (a=b ∧ b≤1 ∧ 55*N≤100*h ∧ 100*h≤57*N ∧
       1000*v < 160*12*y*N^3 ∧ 1000*s ≤ -(55*12)*e*y*N^3))

theorem Bound.survivor (c : Bound N r L P Y S₀ T₀ H Z B Y₀ e)
    (hn : 144 ≤ N) (py : 0 < y)
    (ea : a=b → e=2*r)
    (ve : v=(2*N+e)*(S₀-B)-T₀-Z+Y₀)
    (se : s=2*e*S₀-(4*e+4*N)*B+2*Y₀)
    (check : Checks N h a b y e B v s) :
    a=b ∧ b≤1 ∧ 55*N≤100*h ∧ 100*h≤57*N ∧ L-r<3 ∧
    1000*(2*(N+r)*(S₀-P)-T₀-H+Y) < 160*12*y*N^3 := by
  obtain ⟨j,nj,lj,g⟩ := c.shift ve se
  have rp := c.rp
  have er := c.er
  have ep : 0 < e := by grind
  have sq := Exterior.square j
  have bj := Rat.mul_nonneg (Rat.le_of_lt c.bp) sq
  rcases check with ⟨pos,no|⟨eq,sm,lo,hi,cap,sw⟩⟩
  · have q := Rat.mul_le_mul_of_nonneg_right (show s ≤ max 0 s by rw [Rat.max_def];split <;> grind) nj
    have f := Rat.mul_nonneg (Rat.le_of_lt pos) (show 0 ≤ 2*e*v+max 0 s*j-2*B*j^2 by grind)
    have := Exterior.square (4*B*j-max 0 s)
    grind
  refine ⟨eq,sm,lo,hi,?_,?_⟩
  · apply Classical.byContradiction
    intro bad
    have ee := ea eq
    have l := Rat.mul_pos (Rat.mul_pos ep py) (Rat.pow_pos (n:=3) (show 0 < N by grind))
    have k := Rat.mul_le_mul_of_nonneg_left (show 6 ≤ j by grind) (show 0 ≤ -s by grind)
    have f := Rat.mul_lt_mul_of_pos_left cap ep
    grind
  · have ee := ea eq
    rw [ee] at ve
    have := Rat.mul_le_mul_of_nonneg_left c.lp (show 0 ≤ N+r by grind)
    have := c.yp
    have := c.target
    grind

#print axioms Bound.survivor
end Lollipop.Medium
