import Domain
import Comparison
import Reduction
import Exterior

/-! Interface to the Bernstein certificates: all normalization constants
    are converted explicitly. No numerical evaluation of a real optimum. -/
namespace Lollipop.Rank.Locate
set_option maxHeartbeats 2500000

variable {N h A ell SN Sh K D M x v w s b : Rat}

theorem beta_input (hh : 0 < h) (ha : 0 ≤ A) (hw : h*w=1) (hv : 2*A=v*h^2)
    (chord : 2*h*M ≤ 3*h+A) (diam : 4*h*M ≤ 3*A ∨ 10*h*M ≤ 21)
    (hb : Domain.β x v w=6000*b) :
    ∃ μ : Rat, M ≤ h*μ ∧ 6*b=(1+w)*(3-2*x+2*x*w)-6*(x*w^2)-3*(2-2*x+x*v)*μ := by
  unfold Domain.β at hb
  split at hb
  · let μ := (1125*v+6300*w^2)/3000
    have eq : μ*3000=1125*v+6300*w^2 :=
      Rat.div_mul_cancel (by decide : (3000:Rat) ≠ 0)
    have f := congrArg (fun z : Rat => h^2*z) eq
    have e : h^2*w^2=1 := by rw [show h^2*w^2=(h*w)^2 by grind, hw]; grind
    have g : 3000*h^2*μ=2250*A+6300 := by
      calc
        _ = h^2*(μ*3000) := by grind
        _ = 1125*(v*h^2)+6300*(h^2*w^2) := by rw [eq]; grind
        _ = _ := by rw [← hv,e]; grind
    refine ⟨μ,?_,?_⟩
    · apply Rat.le_of_mul_le_mul_left _ hh
      grind
    · unfold Domain.B₁ at hb
      rw [← eq] at hb
      grind
  · let μ := (750*v+4500*w)/3000
    have eq : μ*3000=750*v+4500*w :=
      Rat.div_mul_cancel (by decide : (3000:Rat) ≠ 0)
    have g : 3000*h^2*μ=1500*A+4500*h := by
      calc
        _ = h^2*(μ*3000) := by grind
        _ = 750*(v*h^2)+4500*h*(h*w) := by rw [eq]; grind
        _ = _ := by rw [← hv,hw]; grind
    refine ⟨μ,?_,?_⟩
    · apply Rat.le_of_mul_le_mul_left _ hh
      grind
    · unfold Domain.B₂ at hb
      rw [← eq] at hb
      grind

def Fscaled (r : Rat) := 134*(1+r)^5+125*r*(1+r)^4

theorem scale_F {r : Rat} (nr : N*r=1) :
    Exterior.F (N+1) = N^5*Fscaled r := by
  have a : N*(1+r)=N+1 := by grind
  unfold Exterior.F Fscaled
  calc
    _ = 134*(N*(1+r))^5+125*(N*r)*(N*(1+r))^4 := by rw [nr,a]; grind
    _ = _ := by grind

theorem scale_SN {r : Rat} (nr : N*r=1) (e : 6*SN=N*(N+1)*(N+2))
    (f : 6*s=(1+r)*(1+2*r)) : SN=N^3*s := by
  have a : 6*SN=N*(N*(1+r))*(N*(1+2*r)) := by
    rw [show N*(1+r)=N+1 by grind,show N*(1+2*r)=N+2 by grind,e]
  have u : N*(N*(1+r))*(N*(1+2*r))=N^3*(6*s) := by rw [f]; grind
  grind

/-- The normalized witness above F must be strictly inside the three
    specified faces, where the slope certificate is strictly negative. -/
theorem boxes {z V y : Rat}
    (xl : 0 < x) (xh : x ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (wl : 0 ≤ w) (wh : 144*w ≤ 1) (hc : 0 < 1-w-v) (hy : 0 ≤ y)
    (hb : Domain.β x v w=6000*b) (hs : Domain.S x w=6000*s)
    (hz : x^2*b ≤ z) (above : Fscaled (x*w) ≤ 6250*V)
    (bound : x^2*(1-w-v)*V ≤ x^2*(1-w-v)*((2*(x*w)+x^2*(1-w-v))*(s-z)
        +2*y*(s-2*z))-4*z*y^2) :
    520 < 1000*x ∧ 1000*x < 600 ∧ 1000*v < 60 ∧ 6000*(s-2*z) < -21 := by
  have norm := Comparison.normalized xl (Rat.mul_nonneg (Rat.le_of_lt xl) wl) hc hy hz bound
  have inside : ¬ (1000*x ≤ 520 ∨ 600 ≤ 1000*x ∨ 60 ≤ 1000*v) := by
    intro out
    obtain ⟨p,q,g⟩ := Domain.outside_boxes (Rat.le_of_lt xl) xh vl vh wl wh (Rat.le_of_lt hc) out
    let f := Fscaled (x*w)/6250
    have ef : f*6250=Fscaled (x*w) := Rat.div_mul_cancel (by decide : (6250:Rat) ≠ 0)
    let base := (2*(x*w)+x^2*(1-w-v))*(s-x^2*b)
    have es : Domain.U x w (Domain.β x v w) = 6000*(s-2*x^2*b) := by
      unfold Domain.U
      rw [hb,hs]; grind
    have eg : Domain.G x v w (Domain.β x v w)=150000*(f-base) := by
      unfold Domain.G base
      rw [hb,hs]
      unfold Fscaled at ef
      grind
    unfold Domain.J at g
    obtain ⟨bp,gp,sign⟩ := Comparison.decode (c:=1-w-v) _ _ _ hb es eg p q g
    have e := Comparison.exclude (W:=V-base) hc bp hy norm gp sign
    grind
  have near := Domain.near_box (x:=x) (v:=v) (w:=w)
    (by grind) (by grind) vl (by grind) wl wh
  unfold Domain.U at near
  rw [hs,hb] at near
  grind

#print axioms boxes
end Lollipop.Rank.Locate
