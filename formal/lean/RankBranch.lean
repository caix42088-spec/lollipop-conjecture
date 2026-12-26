import RankMerge
import AssemblyMerges


namespace Lollipop.Assembly.Forest
open Network Local Blocks Graph Graph.PathHit.Correction
set_option maxHeartbeats 2400000

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {g : Census.Valid A vs} {N : Nat} {b : Piece (edges A vs)} {i : V}

def reserve (m t : Rat) := 2*(m-2*t+1)

omit [DecidableEq V] in
theorem outward_schedule {E : List (Edge V)} {t : Rat} (len : vs.length=N+1)
    (heavy : 2*t ≤ (E.length:Rat)+1) :
    Schedule E vs (outwardP N E.length) t (reserve E.length t) := by
  refine ⟨outward_zero _ _,?_,by unfold reserve; grind,.inr Rat.le_refl⟩
  intro a _ _ h
  rw [outward_increment,len,Rat.max_def]
  split <;> grind

/-- Numeric estimates using only the location, missing-edge count and
    diameter of the selected core. -/
private theorem bonus_bound {h t m N K M D F : Rat} (hh : 144 ≤ h)
    (e : N=h+t) (lo : 2*h ≤ 3*t) (hi : t ≤ h) (small : 25*t ≤ 12*N)
    (f : F=0 ∨ F=1) (em : 2*m=h*(h+1)+2*t-2*F)
    (r : Radius h F K D M) :
    2*t ≤ m+1 ∧ 268*N^2 < 2000*(m-N) ∧ 143*(2*m*M) ≤ 2*(N+1)*N+1716 := by
  have a := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h-144 by grind)
  have b := Rat.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ 2*h+t-1 by grind)
  have mmax : 2*m ≤ (N+1)*N := by rw [e]; grind
  have hm : 2*t ≤ m+1 := by grind
  have v := r.dense
  have pm := r.positive
  have z := Rat.mul_le_mul_of_nonneg_right (show 143 ≤ h-F by grind) pm
  have q := Rat.mul_le_mul_of_nonneg_left (show 143*M ≤ 2 by grind) (show 0 ≤ m by grind)
  refine ⟨hm,?_,by grind⟩
  have he : h*(h-1)-2 ≤ 2*(m-N) := by grind
  exact Rank.Near.cycle_lower (by grind) (by grind : 13*N ≤ 25*h) he

theorem no_branch {N m t B H X U G : Rat} {ms : Joins}
    (hn : 240 ≤ N) (ht : 0 ≤ t) (small : 25*t ≤ 12*N)
    (count : 268*N^2 < 2000*(m-N)) (bonus : 143*B ≤ 2*(N+1)*N+1716)
    (nn : 0 ≤ B) (cross : X ≤ total ms prod)
    (valid : ∀ z ∈ ms, ValidJoin t z)
    (cost : H ≤ G + U + B*X) (exactCost : G + total ms (loss (outwardP N m)) = outwardP N m t)
    (near : 1000*(outwardP N m t+U-H) ≤ 260*N^3) : ms=[] := by
  apply Classical.byContradiction
  intro ne
  have s := total_margin (N:=N) (m:=m) (B:=B) (q:=260*N^3) ne
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))) (by
      intro z hz
      obtain ⟨ia,ib,pa,pb,hab⟩ := valid z hz
      exact large_margin hn ht small count bonus ia ib pa pb hab)
  change _ < 1000*(total ms (loss (outwardP N m))-B*total ms prod) at s
  have d := Rat.mul_le_mul_of_nonneg_left cross nn
  grind


theorem core_cap (s : Selected g N b i) (single : Single vs b)
    {M : Rat} (pos : 0 ≤ M)
    (cap : ∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance g.con x y ≤ M) :
    routed (hittingTime g.con) vs b ≤
      base (2*(edges A vs).length) (width b) (outside vs b)
        (Ksum g.con b) (Dsum g.con b i) (delta b) +
      2*((edges A vs).length:Rat)*M*cross vs b := by
  have simple := simple_edges g
  let u : Estimate b := {
    R := resistance g.con
    K := Ksum g.con b
    D := Dsum g.con b i
    M := M
    δ := delta b
    positive := by rw [delta,Rat.max_def]; split <;> grind
    degree := fun _ hj => degree_delta simple s.atom s.large hj
    simple := fun _ _ _ _ ne => projected_simple simple b ne
    current := fun x _ y _ _ => ⟨voltage g.con x y,voltage_current g.con x y,voltage_zero g.con x y,rfl⟩
    diag := fun x _ => voltage_zero g.con x x
    kirchhoff := Rat.le_refl
    row := s.maximum
    total_exact := rfl
    attained := ⟨i,s.root,rfl⟩
    diameter := cap
    nonneg := pos }
  exact routed_bound (hittingTime g.con) u (hittingTime_equation g.con) vs (extras vs b)
    (by intro x _; unfold extras; grind) (fun _ h => extras_nn g.con single h)
    (width b) (outside vs b) (by unfold width; grind) (sum_extras vs b)

omit [DecidableEq V] in
theorem outside_eq (b : Piece (edges A vs)) (len : vs.length=N+1) :
    outside vs b = (N:Rat)-width b := by
  unfold outside width
  rw [len]
  grind

theorem outward_eq (s : Selected g N b i) (len : vs.length=N+1)
    (lo : 13*(N:Rat) < 25*width b) (m : Rat) :
    outwardP N m (outside vs b) = 2*m*S N (N-hNat b:Nat)-Budget.T N (N-hNat b) := by
  have w := width_count s.atom
  have f := s.fit
  have nat : hNat b ≤ N := Rat.natCast_le_natCast.mp (by rw [← w]; exact f)
  have diff := congrArg (fun j : Nat => (j:Rat)) (Nat.add_sub_of_le nat)
  have eq : ((N-hNat b:Nat):Rat) = (N:Rat)-width b := by grind
  have t : 2*(N-hNat b) ≤ N+1 := Rat.natCast_le_natCast.mp (by grind)
  rw [outside_eq b len,← eq]
  have h := Budget.q_eq N (N-hNat b) t
  unfold outwardP S
  grind

theorem large_schedule (s : Selected g N b i) (len : vs.length=N+1)
    (lo : 13*(N:Rat) < 25*width b) :
    Schedule (edges A vs) vs (outwardP N (edges A vs).length)
      (outside vs b) (reserve (edges A vs).length (outside vs b)) := by
  apply outward_schedule len
  rw [outside_eq b len]
  have p := s.positive
  have t := s.total
  have v := Rat.natCast_nonneg (a:=N)
  grind

theorem large_tight (s : Selected g N b i) (len : vs.length=N+1)
    (big : 144 ≤ width b) (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (single : Single vs b) {bs : List (Piece (edges A vs))} {ms : Joins} {γ : Rat}
    (a : Merged g.con vs (outwardP N (edges A vs).length) b γ bs ms) :
    ms=[] := by
  obtain ⟨lo,hi,f,_,gap⟩ := s.large_control big high
  have r := single.rank_eq
  rw [len] at r
  have h : ((edges A vs).length:Rat) = (N:Rat)+rank b := by grind
  have e := outside_eq b len
  have hn : 240 ≤ (N:Rat) := by grind
  have he : 2*((edges A vs).length:Rat) =
      width b*(width b+1)+2*outside vs b-2*missing b := by
    rw [h,e]
    unfold missing choose
    grind
  obtain ⟨x,_,y,_,cap,rad⟩ := s.radius
  have df : missing b=0 ∨ missing b=1 := f.imp And.left And.left
  obtain ⟨_,cycles,cost⟩ := bonus_bound big (by grind : (N:Rat)=width b+outside vs b)
    (by grind) (by grind) (by grind) df he rad
  have core := core_cap s single rad.positive cap
  have cmp := global_bound (hittingTime g.con) (hittingTime_equation g.con) g.con a.cover vs
  rw [cons_total] at cmp
  change Census.HT g ≤ _ at cmp
  let U := base (2*(edges A vs).length) (width b) (outside vs b)
    (Ksum g.con b) (Dsum g.con b i) (delta b)
  have weak : Census.HT g ≤ total bs (routed (hittingTime g.con) vs) + U +
      2*((edges A vs).length:Rat)*resistance g.con x y*cross vs b := by
    unfold U
    grind
  have pb := Rat.mul_nonneg (show 0 ≤ 2*((edges A vs).length:Rat) by grind) rad.positive
  refine no_branch hn (by grind : 0 ≤ outside vs b) (by grind) cycles cost pb a.cross_le
    a.bill.valid weak a.bill.exactCost ?_
  rw [outward_eq s len lo]
  unfold U
  rw [e,h]
  unfold base
  unfold deduction at gap
  have pos := Rat.pow_pos (n:=3) (show 0 < (N:Rat) by grind)
  grind

#print axioms no_branch
#print axioms large_tight
end Lollipop.Assembly.Forest
