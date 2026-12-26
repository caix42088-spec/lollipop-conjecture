import RankSelected
import AssemblyLarge
import RankNearLoss

namespace Lollipop.Assembly
open Network Local Graph Blocks Rank.Locate
set_option maxHeartbeats 2500000

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {g : Census.Valid A vs} {N : Nat} {b : Piece (edges A vs)} {i : V}

/-- Localization and slope, instantiated with a genuine representative block. -/
theorem Selected.locate (s : Selected g N b i) (big : 144 ≤ width b)
    (high : Exterior.F ((N:Rat)+1) ≤ 6250*Census.HT g) :
    let h := width b
    let B := surplus N h (Ksum g.con b) (Dsum g.con b i)
    let u := ((edges A vs).length:Rat)-N-rank b
    13*(N:Rat) < 25*h ∧ 5*h < 3*(N:Rat) ∧ 100*missing b < 3*h^2 ∧
    2000*(S N N-2*B) < -7*(N:Rat)^3 ∧
    1000*Census.HT g ≤ 1000*(2*((N:Rat)+rank b)*(S N N-B)-Budget.T N N+
      Budget.T N (hNat b)-deduction h ((N:Rat)-h) (delta b))-7*u*(N:Rat)^3 := by
  obtain ⟨x,_,y,_,cap,r⟩ := s.radius
  obtain ⟨a,eq⟩ := missing_count s.atom s.positive s.cap
  have d : 4*width b*resistance g.con x y ≤ 3*missing b ∨
      10*width b*resistance g.con x y ≤ 21 := by
    by_cases h : 3 ≤ a
    · exact .inl (r.many big (by rw [eq]; exact Rat.natCast_le_natCast.mpr h))
    · exact .inr (r.few big (by rw [eq]; exact Rat.natCast_le_natCast.mpr (by omega : a ≤ 2)))
  exact Rank.Locate.locate (s.witness big high (fun _ hx _ hy _ => cap _ hx _ hy) r.chord d)

theorem Selected.near_data (s : Selected g N b i) (big : 144 ≤ width b)
    (lo : 13*(N:Rat) < 25*width b) (hi : 5*width b < 3*(N:Rat)) :
    Rank.Near.Data (N+1) (hNat b+1) (width b) ((N:Rat)-width b)
      (choose (width b+1)) (choose (width b+1)+((N:Rat)-width b))
      (S N (N-hNat b:Nat)) (Budget.T N (N-hNat b)) := by
  have w := width_count s.atom
  have f := s.fit
  have nat : hNat b ≤ N := Rat.natCast_le_natCast.mp (by rw [← w]; exact f)
  have diff := congrArg (fun j : Nat => (j:Rat)) (Nat.add_sub_of_le nat)
  have eq : ((N-hNat b:Nat):Rat) = (N:Rat)-width b := by grind
  have t : 2*(N-hNat b) ≤ N+1 := Rat.natCast_le_natCast.mp (by grind)
  refine ⟨⟨big,by grind,by grind,?_,rfl,?_⟩,by grind,by grind,?_⟩
  · unfold choose; grind
  · rw [sixS,eq]
    grind
  · rw [Budget.q_eq N (N-hNat b) t,eq]
    unfold Local.Q6
    grind

/-- Scalar assumptions for the narrow band after localization. They retain
    only a single block's row sum, pair sum and diameter. -/
structure Contender (n p : Nat) (h t C m S Q A K D M N u H : Rat) : Prop where
  data : Rank.Near.Data n p h t C m S Q
  size : N=h+t
  tail : 25*t ≤ 12*N
  nonneg : 0 ≤ u
  missing_nat : IsCount A
  enough : 0 ≤ m-A
  diameter : Radius h A K D M
  high : Rank.Near.threshold n ≤ H
  upper : 1000*H ≤ 1000*(2*(m-A)*(S+K+t*D)-Q-max 2 (h-A)*(C+t*h))-7*u*N^3

theorem Selected.contender (s : Selected g N b i) (big : 144 ≤ width b)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ M, Contender (N+1) (hNat b+1) (width b) ((N:Rat)-width b)
      (choose (width b+1)) (choose (width b+1)+((N:Rat)-width b))
      (S N (N-hNat b:Nat)) (Budget.T N (N-hNat b)) (missing b)
      (Ksum g.con b) (Dsum g.con b i) M N
      (((edges A vs).length:Rat)-N-rank b) (Census.HT g) := by
  have fit := s.fit
  have na : 145 ≤ N+1 := Rat.natCast_le_natCast.mp (by grind)
  have hF := PathHit.Correction.outside_target (N+1) na
  change Exterior.F ((N+1:Nat):Rat) < 6250*Rank.Near.threshold (N+1) at hF
  rw [Rat.natCast_add] at hF
  obtain ⟨lo,hi,_,_,up⟩ := s.locate big (by grind)
  obtain ⟨x,_,y,_,_,r⟩ := s.radius
  have w := width_count s.atom
  have nat : hNat b ≤ N := Rat.natCast_le_natCast.mp (by rw [← w]; exact fit)
  have a := s.total
  have z := s.positive
  have m : choose (width b+1)+((N:Rat)-width b)-missing b = (N:Rat)+rank b := by
    unfold missing choose
    grind
  refine ⟨_,s.near_data big lo hi,by grind,by grind,by grind,
    missing_count s.atom z s.cap,by grind,r,high,?_⟩
  have e := rank_path nat
  rw [← w] at e
  have f := rank_tail nat
  have id : S N N-surplus N (width b) (Ksum g.con b) (Dsum g.con b i) =
      S N (N-hNat b:Nat)+Ksum g.con b+((N:Rat)-width b)*Dsum g.con b i := by
    unfold surplus
    grind
  rw [m]
  change 1000*Census.HT g ≤ _ at up
  rw [id] at up
  unfold deduction delta at up
  unfold missing
  grind


section
variable {n p : Nat} {h t C m S Q F K D M N u H : Rat}

theorem Contender.control (r : Contender n p h t C m S Q F K D M N u H) :
    ((F=0 ∧ u<24) ∨ (F=1 ∧ u<3)) ∧ K+t*D ≤ 3*N ∧
    1000*((2*(m-F)*(S+K+t*D)-Q-max 2 (h-F)*(C+t*h))-Rank.Near.threshold n) < 169*N^3 := by
  have nr := r.data.near
  have hh := nr.size
  have hl := nr.lower
  have he := r.size
  have hu := r.tail
  have hn : 240 ≤ N := by grind
  have pn : 0 < N := by grind
  have pu := r.nonneg
  have tp : 0 < t := by grind
  have kc := r.diameter.Kcap
  have dc := r.diameter.Dcap
  have dense := r.diameter.dense
  have high := r.high
  have upper := r.upper
  have nn := r.enough
  have loss := Rat.mul_nonneg pu (Rat.pow_nonneg (n:=3) (Rat.le_of_lt pn))
  have cp := (Comparison.prelim nr).2.2.1
  have cost := Rat.mul_pos tp (show 0 < h by grind)
  have zero : 0 ≤ max 2 (h-F)*(C+t*h) := by
    apply Rat.mul_nonneg _ (by grind)
    rw [Rat.max_def]; split <;> grind
  have nf : 0 ≤ F := by
    obtain ⟨l,e⟩ := r.missing_nat
    rw [e]
    exact Rat.natCast_nonneg
  have f : F ≤ 19 := by
    by_cases h₁ : 20 ≤ F
    · have a := Rank.Near.exclude_high r.data h₁ nn (r.diameter.many hh (by grind)) kc dc
      grind
    obtain ⟨l,e⟩ := r.missing_nat
    have q : l < 20 := Rat.natCast_lt_natCast.mp (by grind)
    rw [e]
    exact Rat.natCast_le_natCast.mpr (by omega : l ≤ 19)
  have pos : 0 ≤ h-F := by grind
  have kb : (h-F)*(K-h) ≤ 2*F := by
    have a := Rat.mul_le_mul_of_nonneg_left kc pos
    have b := Rat.mul_le_mul_of_nonneg_left dense nf
    grind
  have db : (h-F)*D ≤ 2*h := by
    have a := Rat.mul_le_mul_of_nonneg_left dc pos
    have b := Rat.mul_le_mul_of_nonneg_left dense (by grind : 0 ≤ h)
    grind
  rw [Rat.max_def,ite_eq_left (by grind : 2 ≤ h-F)] at upper ⊢
  have low : F < 2 := by
    apply Classical.byContradiction
    intro neg
    have a := Rank.Near.exclude_small r.data (by grind : 2 ≤ F) f nn kb db
    grind
  have k : K ≤ h+1 := by
    apply Rat.le_of_mul_le_mul_left _ (by grind : 0 < h-F)
    grind
  have d : D ≤ 3 := by
    apply Rat.le_of_mul_le_mul_left _ (by grind : 0 < h-F)
    grind
  have c := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt tp)
  have merged : K+t*D ≤ 3*N := by grind
  have cases : F=0 ∨ F=1 := by
    obtain ⟨l,e⟩ := r.missing_nat
    have l₂ : l < 2 := Rat.natCast_lt_natCast.mp (by grind)
    have : l=0 ∨ l=1 := by omega
    rcases this with rfl|rfl <;> grind
  rcases cases with eq|eq
  · have q : K+t*D ≤ h+2*t := by
      have g : D ≤ 2 := by rw [eq] at db; apply Rat.le_of_mul_le_mul_left _ (by grind : 0 < h); grind
      have t₁ := Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt tp)
      rw [eq] at kc
      grind
    have b := Rank.Near.benchmark r.data
    have w := Rank.Near.tail_upper nr he hu
    have q' := Rat.mul_le_mul_of_nonneg_left q (show 0 ≤ m by grind)
    have m' := nr.edges
    have c' := nr.clique
    have c₁ := congrArg (fun z : Rat => t*z) c'
    have id : 2*m*(h+2*t)-h*(C+t*h)-(h*C+t*h^2)=4*t*N := by rw [he,m']; grind
    have cap := Rat.mul_le_mul_of_nonneg_left (show 2*t ≤ N by grind) (Rat.le_of_lt pn)
    have y := Rat.mul_pos (Rat.pow_pos (n:=2) pn) (show 0 < 9*N-2000 by grind)
    have gap : 1000*(2*(m-F)*(S+K+t*D)-Q-(h-F)*(C+t*h)-Rank.Near.threshold n) < 168*N^3 := by
      rw [eq]; grind
    have ext : u < 24 := by
      apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (Rat.pow_pos (n:=3) pn))
      grind
    have z := Rat.pow_pos (n:=3) pn
    exact ⟨.inl ⟨eq,ext⟩,merged,by grind⟩
  · rw [eq] at kb db upper ⊢
    have ext := Rank.Near.deleted_limit r.data he (K:=K) (u:=u) (by grind) db (by grind)
    have gap := Rank.Near.deleted_gap r.data he (K:=K) (by grind) db
    exact ⟨.inr ⟨rfl,ext⟩,merged,gap⟩

end


theorem Selected.large_control (s : Selected g N b i) (big : 144 ≤ width b)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    let h := width b
    let u := ((edges A vs).length:Rat)-N-rank b
    let t := (N:Rat)-h
    let V₀ := 2*((N:Rat)+rank b)*(S N (N-hNat b:Nat)+Ksum g.con b+t*Dsum g.con b i)-
      Budget.T N (N-hNat b)-deduction h t (delta b)
    13*(N:Rat) < 25*h ∧ 5*h < 3*(N:Rat) ∧
    ((missing b=0 ∧ u<24) ∨ (missing b=1 ∧ u<3)) ∧
    Ksum g.con b+t*Dsum g.con b i ≤ 3*(N:Rat) ∧
    1000*(V₀-Rank.Near.threshold (N+1)) < 169*(N:Rat)^3 := by
  have fit := s.fit
  have na : 145 ≤ N+1 := Rat.natCast_le_natCast.mp (by grind)
  have hF := PathHit.Correction.outside_target (N+1) na
  change Exterior.F ((N+1:Nat):Rat) < 6250*Rank.Near.threshold (N+1) at hF
  rw [Rat.natCast_add] at hF
  obtain ⟨lo,hi,_⟩ := s.locate big (by grind)
  obtain ⟨M,c⟩ := s.contender big high
  obtain ⟨e,v,w⟩ := c.control
  refine ⟨lo,hi,e,v,?_⟩
  have m : choose (width b+1)+((N:Rat)-width b)-missing b = (N:Rat)+rank b := by
    unfold missing choose
    grind
  rw [m] at w
  exact w

#print axioms Selected.locate
#print axioms Selected.contender
#print axioms Contender.control
#print axioms Selected.large_control
end Lollipop.Assembly
