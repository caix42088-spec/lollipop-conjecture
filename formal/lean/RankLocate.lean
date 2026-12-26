import RankBoxes

/-! From an actual scalar representative-block inequality (9) to
    localization and the linear exterior penalty. -/
namespace Lollipop.Rank.Locate
set_option maxHeartbeats 2200000

def budget (N h Sh K D : Rat) := Sh-K-(N-h)*D

structure Witness (N h A ell L SN Sh K D M T Th d H : Rat) : Prop where
  big : 144 ≤ h
  fits : h ≤ N
  missing : 0 ≤ A
  cycles : 2*ell = h*(h-1)-2*A
  pos : 0 < ell
  total : ell ≤ L
  paths : 6*SN=N*(N+1)*(N+2)
  prefix_paths : 6*Sh=h*(h+1)*(3*N+2-2*h)
  kirchhoff : K ≤ h+A*M
  row : D ≤ h*M
  chord : 2*h*M ≤ 3*h+A
  diameter : 4*h*M ≤ 3*A ∨ 10*h*M ≤ 21
  path_tail : Th-d ≤ T
  weak : Th-d ≤ 2*N*budget N h Sh K D
  representative : ell*H ≤ ell*(2*(N+L)*SN-T)-L*(2*(N+L)*budget N h Sh K D-Th+d)
  high : Exterior.F (N+1) ≤ 6250*H

variable {N h A ell L SN Sh K D M T Th d H B : Rat}

theorem envelope (he : 0 < ell) (hl : ell ≤ L)
    (tail : Th-d ≤ T) (weak : Th-d ≤ 2*N*B)
    (wit : ell*H ≤ ell*(2*(N+L)*SN-T)-L*(2*(N+L)*B-Th+d)) :
    ell*H ≤ ell*(2*(N+ell)*(SN-B)+2*(L-ell)*(SN-2*B))-2*B*(L-ell)^2 := by
  have a := Rat.mul_le_mul_of_nonneg_left tail (Rat.le_of_lt he)
  have b := Rat.mul_le_mul_of_nonneg_left weak (show 0 ≤ L-ell by grind)
  grind

theorem slope_transfer (he : 0 < ell) (hl : ell ≤ L) (hb : 0 ≤ B)
    (weak : Th-d ≤ 2*N*B)
    (wit : ell*H ≤ ell*(2*(N+L)*SN-T)-L*(2*(N+L)*B-Th+d))
    (slope : 2000*(SN-2*B) ≤ -7*N^3) :
    1000*H ≤ 1000*(2*(N+ell)*(SN-B)-T+Th-d)-7*(L-ell)*N^3 := by
  have a := Rat.mul_le_mul_of_nonneg_left weak (show 0 ≤ L-ell by grind)
  have b := Rat.mul_nonneg hb (Comparison.square (L-ell))
  have f : H ≤ 2*(N+ell)*(SN-B)-T+Th-d+2*(L-ell)*(SN-2*B) := by
    apply Rat.le_of_mul_le_mul_left _ he
    grind
  have g := Rat.mul_le_mul_of_nonneg_left slope (show 0 ≤ L-ell by grind)
  grind

private theorem ratio (a : Rat) {b : Rat} (hb : 0 < b) : b*(a/b)=a := by
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt hb)]

private theorem ranges {x v w : Rat} (hh : 144 ≤ h) (hf : h ≤ N)
    (ha : 0 ≤ A) (he : 0 < ell) (ec : 2*ell=h*(h-1)-2*A)
    (ex : N*x=h) (ew : h*w=1) (ev : v*h^2=2*A) :
    0 < x ∧ x ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ w ∧ 144*w ≤ 1 ∧
    0 < 1-w-v ∧ 2*ell=N^2*x^2*(1-w-v) := by
  have ph : 0 < h := by grind
  have pn : 0 < N := by grind
  have p2 := Rat.pow_pos (n:=2) ph
  have hx : 0 < x := by apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pn); grind
  have hu : x ≤ 1 := by apply Rat.le_of_mul_le_mul_left _ pn; grind
  have hw : 0 ≤ w := by apply Rat.le_of_mul_le_mul_left _ ph; grind
  have wh := Rat.mul_le_mul_of_nonneg_right hh hw
  have vl : 0 ≤ v := by apply Rat.le_of_mul_le_mul_right _ p2; grind
  have id : 2*ell=h^2*(1-w-v) := by
    rw [ec, ← ev, show h^2*(1-w-v) = h^2-h*(h*w)-v*h^2 by grind,ew]
    grind
  have c : 0 < 1-w-v := by apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt p2); grind
  refine ⟨hx,hu,vl,by grind,hw,by grind,c,?_⟩
  rw [id,←ex]
  grind

theorem locate (a : Witness N h A ell L SN Sh K D M T Th d H) :
    13*N < 25*h ∧ 5*h < 3*N ∧ 100*A < 3*h^2 ∧
    2000*(SN-2*budget N h Sh K D) < -7*N^3 ∧
    1000*H ≤ 1000*(2*(N+ell)*(SN-budget N h Sh K D)-T+Th-d)-7*(L-ell)*N^3 := by
  have hh := a.big
  have hf := a.fits
  have ph : 0 < h := by grind
  have pn : 0 < N := by grind
  have pl := a.total
  let x := h/N
  let w := 1/h
  let v := 2*A/h^2
  let b := Domain.β x v w/6000
  let s := Domain.S x w/6000
  let y := (L-ell)/N^2
  let z := budget N h Sh K D/N^3
  let V := H/N^5
  have ex : N*x=h := ratio _ pn
  have ew : h*w=1 := ratio _ ph
  have ev : v*h^2=2*A := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (n:=2) ph))
  have eb : Domain.β x v w=6000*b := (ratio _ (by decide : (0:Rat) < 6000)).symm
  have es : Domain.S x w=6000*s := (ratio _ (by decide : (0:Rat) < 6000)).symm
  have ey : L-ell=N^2*y := (ratio _ (Rat.pow_pos (n:=2) pn)).symm
  have ez : budget N h Sh K D=N^3*z := (ratio _ (Rat.pow_pos (n:=3) pn)).symm
  have eV : H=N^5*V := (ratio _ (Rat.pow_pos (n:=5) pn)).symm
  have nr : N*(x*w)=1 := by rw [← Rat.mul_assoc,ex,ew]
  obtain ⟨xl,xu,vl,vu,wl,wu,c,rank⟩ := ranges hh hf a.missing a.pos a.cycles ex ew ev
  obtain ⟨μ,hm,hb⟩ := beta_input ph a.missing ew ev.symm a.chord a.diameter eb
  have low : N^3*x^2*b ≤ budget N h Sh K D :=
    Reduction.beta_bound ph (show 0 ≤ N-h by grind) a.missing a.prefix_paths rfl a.kirchhoff a.row hm
      ex.symm ew ev.symm hb
  have hz : x^2*b ≤ z := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=3) pn)
    rw [ez] at low
    grind
  have hy : 0 ≤ y := by apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=2) pn); grind
  have se := scale_SN nr a.paths (s:=s) (by unfold Domain.S at es; grind)
  have high : Fscaled (x*w) ≤ 6250*V := by
    have t := a.high
    rw [scale_F nr,eV] at t
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=5) pn)
    grind
  have bound := envelope a.pos pl a.path_tail a.weak a.representative
  have scaled := Reduction.scaling pn nr rank ey se ez eV bound
  obtain ⟨l,u,g,slope⟩ := boxes xl xu vl vu wl wu c hy eb es hz high scaled
  have first := Rat.mul_lt_mul_of_pos_left l pn
  have last := Rat.mul_lt_mul_of_pos_left u pn
  have missing := Rat.mul_lt_mul_of_pos_right g (Rat.pow_pos (n:=2) ph)
  have sl : 2000*(SN-2*budget N h Sh K D) < -7*N^3 := by
    have q := Rat.mul_lt_mul_of_pos_left slope (Rat.pow_pos (n:=3) pn)
    rw [se,ez]
    grind
  have bp := Domain.beta_positive (Rat.le_of_lt xl) xu vl vu wl wu
  have nonneg : 0 ≤ budget N h Sh K D := by
    have q := Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (n:=3) pn) (Rat.pow_pos (n:=2) xl))
      (show 0 < b by grind)
    grind
  exact ⟨by grind,by grind,by grind,sl,
    slope_transfer a.pos pl nonneg a.weak a.representative (Rat.le_of_lt sl)⟩

#print axioms locate
end Lollipop.Rank.Locate
