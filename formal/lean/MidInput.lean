import MidCast
import RankSelected
import MidPath
import MediumDiameter
namespace Lollipop.Medium
open Assembly Local Graph Network
set_option maxHeartbeats 2400000

variable {N h m A K D M x y a b r L U F W G Z H z : Rat}

def lowerB (N h b F x y : Rat) :=
  2*y*F-min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y)-(N-h)*min (12*h*x) (2*h*(h+2)*y)
def upperY (N h b G y : Rat) :=
  2*y*G-6*y*max 2 (h-b)*(h*(h+1)+2*(N-h)*h)

theorem relaxed (hh : 2≤h) (fit : h≤N) (py : 0<y) (ma : 0≤A) (ab : A≤b)
    (rc : Radius h A K D M) (cap : y*M ≤ x)
    (ck : 12*K ≤ h*(h+1)*(h+2)) (cd : 6*D ≤ h*(h+2)) :
    lowerB N h b (6*F) x y ≤ 12*y*(F-K-(N-h)*D) ∧
    12*y*(G-deduction h (N-h) (max 2 (h-A))) ≤ upperY N h b (6*G) y := by
  have hn : 0 ≤ h := by grind
  have t : 0 ≤ N-h := by grind
  have yn := Rat.le_of_lt py
  have ax := Rat.mul_le_mul_of_nonneg_left cap ma
  have xp := Rat.mul_nonneg yn rc.positive
  have bx := Rat.mul_le_mul_of_nonneg_right ab (show 0 ≤ x by grind)
  have hy := Rat.mul_le_mul_of_nonneg_left cap hn
  have k := Rat.mul_le_mul_of_nonneg_left rc.Kcap yn
  have d := Rat.mul_le_mul_of_nonneg_left rc.Dcap yn
  have kc := Rat.mul_le_mul_of_nonneg_left ck yn
  have dc := Rat.mul_le_mul_of_nonneg_left cd yn
  have kb : 12*y*K ≤ min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y) := by
    rw [Rat.min_def];split <;> grind
  have db : 12*y*D ≤ min (12*h*x) (2*h*(h+2)*y) := by
    rw [Rat.min_def];split <;> grind
  have e := Rat.mul_le_mul_of_nonneg_left db t
  have mm : max 2 (h-b) ≤ max 2 (h-A) := by
    rw [Rat.max_def,Rat.max_def];split <;> split <;> grind
  have f := Rat.mul_nonneg hn (show 0 ≤ h+1 by grind)
  have u := Rat.mul_nonneg t hn
  have l := Rat.mul_le_mul_of_nonneg_left mm
    (Rat.mul_nonneg yn (show 0 ≤ h*(h+1)+2*(N-h)*h by grind))
  unfold lowerB upperY deduction Assembly.choose
  constructor <;> grind

theorem scale {P Y : Rat} (hn : 0 ≤ N) (rp : 0 < r) (lr : r ≤ L) (er : 2*r ≤ z)
    (py : 0<y) (lp : lowerB N h b (6*F) x y ≤ 12*y*P)
    (yp : 12*y*Y ≤ upperY N h b (6*G) y)
    (ps : P ≤ W) (weak : Y ≤ 2*N*P) (bp : 0 < lowerB N h b (6*F) x y)
    (target : Z ≤ 6*H) (high : H ≤ m)
    (bound : r*m ≤ Blocks.bound N W U P Y r L) :
    Bound N r L (12*y*P) (12*y*Y) (12*y*W) (12*y*U) (12*y*H) (2*y*Z)
      (lowerB N h b (6*F) x y) (upperY N h b (6*G) y) z := by
  have yn := Rat.le_of_lt py
  have k := Rat.mul_le_mul_of_nonneg_left ps yn
  have q := Rat.mul_le_mul_of_nonneg_left weak yn
  have v := Rat.mul_le_mul_of_nonneg_left target yn
  have w := Rat.mul_le_mul_of_nonneg_left high (Rat.le_of_lt rp)
  have t := Rat.mul_le_mul_of_nonneg_left bound yn
  have i := Rat.mul_le_mul_of_nonneg_left w yn
  unfold Blocks.bound at t
  exact ⟨hn,rp,lr,er,lp,yp,by grind,by grind,bp,by grind,by grind⟩

variable {V : Type} [DecidableEq V] {vs : List V} {A₁ : V → V → Bool}
  {g : Census.Valid A₁ vs} {c : Piece (edges A₁ vs)} {i u v : V} {n : Nat}

theorem projected (s : Selected g n c i)
    (major : missing c ≤ b) (choice : Choice (width c) b x y)
    (rc : Radius (width c) (missing c) (Ksum g.con c) (Dsum g.con c i) (resistance g.con u v))
    (hu : u∈c.ports) (hv : v∈c.ports) : 0<y ∧ y*resistance g.con u v ≤ x := by
  have hh := s.large
  have hd := rc.dense
  have ch := rc.chord
  have wp := Rat.mul_le_mul_of_nonneg_right major rc.positive
  rcases choice with ⟨sm,ex,ey⟩|⟨lo,big,hi,ex,ey⟩|⟨ex,ey⟩
  · rw [ex,ey]; constructor <;> grind
  · rw [ex,ey]
    by_cases m : width c-3 ≤ missing c
    · have := s.medium_radius big m (by grind) hu hv
      constructor <;> grind
    have k := Rat.mul_le_mul_of_nonneg_right (show 3 ≤ width c-missing c by grind) rc.positive
    have := Rat.mul_le_mul_of_nonneg_left (show 3*resistance g.con u v ≤ 2 by grind)
      (show 0 ≤ width c by grind)
    constructor <;> grind
  · rw [ex,ey]; constructor <;> grind

theorem ps_le (s : Selected g n c i) :
    surplus n (width c) (Ksum g.con c) (Dsum g.con c i) ≤ Assembly.S n n := by
  have e := s.fit
  have w := width_count s.atom
  have fit : hNat c ≤ n := Rat.natCast_le_natCast.mp (by grind)
  have d := (sum_ge c.ports _ (fun j _ => resistance_nonneg g.con i j)).1
  have k (l : List V) : 0 ≤ pairs (resistance g.con) l := by
    induction l with
    | nil => exact Rat.le_refl
    | cons a l ih =>
      rw [pairs]
      exact Rat.add_nonneg (sum_ge _ _ (fun j _ => resistance_nonneg g.con a j)).1 ih
  have p := rank_path fit
  have y := sixS n (n-hNat c:Nat)
  have r := Rat.natCast_nonneg (a:=n-hNat c)
  have m := Rat.natCast_le_natCast.mpr (show n-hNat c ≤ n by omega)
  have := Rat.mul_nonneg (Rat.mul_nonneg r (show 0 ≤ ((n-hNat c:Nat):Rat)+1 by grind))
    (show 0 ≤ ((n-hNat c:Nat):Rat)+2+3*((n:Rat)-(n-hNat c:Nat)) by grind)
  have := k c.ports
  have := Rat.mul_nonneg (show 0 ≤ (n:Rat)-width c by grind) d
  rw [← w] at p
  unfold surplus Ksum Dsum
  grind

#print axioms relaxed
#print axioms projected
#print axioms ps_le
end Lollipop.Medium
