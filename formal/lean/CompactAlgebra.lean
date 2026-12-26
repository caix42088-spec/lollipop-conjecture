import CompactTest
import MidAlgebra
namespace Lollipop.CompactRange
open Medium (Bound)
set_option maxHeartbeats 2600000
variable {N h r L P Y S₀ T₀ H Z B Y₀ e v s a b y : Rat}

def Checks (N h a b y e B v s : Rat) : Prop :=
  0<B ∧ (16*B*e*v+(max 0 s)^2 < 0 ∨
    (a=b ∧ b≤1 ∧ 52*N≤100*h ∧ 100*h≤58*N ∧
       1000*v < 180*12*y*N^3 ∧ 1000*s ≤ -(50*12)*e*y*N^3))

theorem Bound_survivor (c : Bound N r L P Y S₀ T₀ H Z B Y₀ e)
    (hn : 37 ≤ N) (py : 0 < y)
    (ea : a=b → e=2*r)
    (ve : v=(2*N+e)*(S₀-B)-T₀-Z+Y₀)
    (se : s=2*e*S₀-(4*e+4*N)*B+2*Y₀)
    (check : Checks N h a b y e B v s) :
    a=b ∧ b≤1 ∧ 52*N≤100*h ∧ 100*h≤58*N ∧ L-r<4 ∧
    1000*(2*(N+r)*(S₀-P)-T₀-H+Y) < 180*12*y*N^3 := by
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
    have k := Rat.mul_le_mul_of_nonneg_left (show 8 ≤ j by grind) (show 0 ≤ -s by grind)
    have f := Rat.mul_lt_mul_of_pos_left cap ep
    grind
  · have ee := ea eq
    rw [ee] at ve
    have := Rat.mul_le_mul_of_nonneg_left c.lp (show 0 ≤ N+r by grind)
    have := c.yp
    have := c.target
    grind

#print axioms Bound_survivor
end Lollipop.CompactRange
