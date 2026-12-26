import MidInput
import ShorterCast
import ShorterPath
import ShorterClique
import MediumDiameter30

namespace Lollipop.Shorter
open Medium (lowerB upperY)
open Assembly Local Graph Network
set_option maxHeartbeats 2600000
variable {N h m A K D M x y a b r L U F W G Z H z : Rat}

theorem converted {P Y : Rat} (hn : 64 ≤ N) (py : 0 < y)
    (ea : a=b → h*(h-1)-2*a=2*r)
    (check : Data N h a b Z (6*W) (6*F) (6*U) (6*G) x y)
    (c : Medium.Bound N r L (12*y*P) (12*y*Y) (12*y*W) (12*y*U) (12*y*H) (2*y*Z)
      (lowerB N h b (6*F) x y) (upperY N h b (6*G) y) (h*(h-1)-2*a)) :
    a=b ∧ b≤1 ∧ 54*N≤100*h ∧ 100*h≤57*N ∧ L-r<3 ∧
    1000*(2*(N+r)*(W-P)-U-H+Y)<163*N^3 := by
  let B := lowerB N h b (6*F) x y
  let J := upperY N h b (6*G) y
  let e := h*(h-1)-2*a
  let v := (2*N+e)*(2*y*(6*W)-B)-2*y*(6*U+Z)+J
  let s := 4*y*e*(6*W)-(4*e+4*N)*B+2*J
  have vc : v=(2*N+e)*(12*y*W-B)-12*y*U-2*y*Z+J := by unfold v;grind
  have sc : s=2*e*(12*y*W)-(4*e+4*N)*B+2*J := by unfold s;grind
  obtain ⟨aa,ab,lo,hi,sp,cap⟩ := Bound_survivor c hn py ea vc sc check
  refine ⟨aa,ab,lo,hi,sp,?_⟩
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt py)
  grind

theorem scalar (hn : 64 ≤ N) (hh : 2 ≤ h) (fit : h ≤ N)
    (ma : 0≤A) (aa : a≤A) (ab : A≤b) (py : 0<y)
    (rc : Radius h A K D M) (cap : y*M ≤ x)
    (ck : 12*K ≤ h*(h+1)*(h+2)) (cd : 6*D ≤ h*(h+2))
    (er : 2*r=h*(h-1)-2*A) (rp : 0 < r) (lr : r ≤ L)
    (ps : F-K-(N-h)*D ≤ W)
    (weak : G-deduction h (N-h) (max 2 (h-A)) ≤ 2*N*(F-K-(N-h)*D))
    (target : Z ≤ 6*H) (high : H ≤ m)
    (bound : r*m ≤ Blocks.bound N W U (F-K-(N-h)*D)
      (G-deduction h (N-h) (max 2 (h-A))) r L)
    (check : Data N h a b Z (6*W) (6*F) (6*U) (6*G) x y) :
    A≤1 ∧ 54*N≤100*h ∧ 100*h≤57*N ∧ L-r<3 ∧
    1000*(2*(N+r)*(W-(F-K-(N-h)*D))-U-H+(G-deduction h (N-h) (max 2 (h-A))))<163*N^3 := by
  obtain ⟨l,d⟩ := Medium.relaxed (F:=F) (G:=G) hh fit py ma ab rc cap ck cd
  have e : 2*r ≤ h*(h-1)-2*a := by grind
  have z := Medium.scale (by grind : 0≤N) rp lr e py l d ps weak check.1 target high bound
  obtain ⟨q,w,rest⟩ := converted hn py (by grind) check z
  exact ⟨by grind,rest⟩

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
  rcases choice with ⟨z,ex,ey⟩|⟨sm,ex,ey⟩|⟨lo,big,hi,ex,ey⟩|⟨ex,ey⟩
  · have cap := s.cap
    have nn : 0 ≤ missing c := by unfold missing; grind
    rw [ex,ey]
    exact ⟨by grind,complete_end g.con (simple_edges g) c hu hv (by grind)⟩
  · rw [ex,ey]; constructor <;> grind
  · rw [ex,ey]
    by_cases m : width c-3 ≤ missing c
    · have := s.medium_radius30 (by grind) m (by grind) hu hv
      constructor <;> grind
    have k := Rat.mul_le_mul_of_nonneg_right (show 3 ≤ width c-missing c by grind) rc.positive
    have := Rat.mul_le_mul_of_nonneg_left (show 3*resistance g.con u v ≤ 2 by grind)
      (show 0 ≤ width c by grind)
    constructor <;> grind
  · rw [ex,ey]; constructor <;> grind


#print axioms scalar
end Lollipop.Shorter
