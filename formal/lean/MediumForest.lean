/-
  Removing all exterior branching and testing the root of a nearly
  complete core. The margin below is uniform down to N = 25.
-/
import Bounded
import RankOrdinary
namespace Lollipop.Assembly
open Network Local Blocks Graph Forest Graph.PathHit Graph.PathHit.Correction
set_option maxHeartbeats 3000000

namespace Medium
private theorem margin {N m B t a b : Rat}
    (hn : 25 ≤ N) (ht : 0 ≤ t) (small : 2*t ≤ N)
    (mass : N^2 ≤ 8*(m-t)) (bonus : B ≤ 3*N)
    (ia : IsCount a) (ib : IsCount b) (pa : 0 < a) (pb : 0 < b) (hab : a+b ≤ t) :
    200*N^3 < 1000*(outwardP N m (a+b)-outwardP N m a-outwardP N m b-B*a*b) := by
  have bounds : 1 ≤ a ∧ 1 ≤ b ∧ (a*b=1 ∨ 2 ≤ a*b) := by
    obtain ⟨i,rfl⟩ := ia
    obtain ⟨j,rfl⟩ := ib
    have x := Rat.natCast_pos.mp pa
    have y := Rat.natCast_pos.mp pb
    refine ⟨Rat.natCast_le_natCast.mpr x,Rat.natCast_le_natCast.mpr y,?_⟩
    have q := Nat.mul_pos x y
    rw [← Rat.natCast_mul]
    by_cases e : i*j=1
    · left; rw [e]; rfl
    · right; exact Rat.natCast_le_natCast.mpr (by omega : 2 ≤ i*j)
  obtain ⟨la,lb,p⟩ := bounds
  have sq := Comparison.square N
  have q := Rat.mul_nonneg (show 0 ≤ N by grind) (show 0 ≤ N-25 by grind)
  have d := Rat.mul_nonneg (show 0 ≤ N-2*t by grind) (show 0 ≤ N+2*t by grind)
  have f := Rat.mul_nonneg sq (show 0 ≤ N-25 by grind)
  have g := Rat.mul_nonneg sq (show 0 ≤ N-2*t by grind)
  have e := Rat.mul_le_mul_of_nonneg_right mass (by grind : 0 ≤ N-t)
  have e₂ := Rat.mul_le_mul_of_nonneg_right (show N^2 ≤ 8*m by grind) (by grind : 0 ≤ N-2)
  have y : 200*N^3 < 1000*(2*(N-2)*(m-2)-1-(N+1)-B) := by grind
  have x : 100*N^3 < 1000*(2*(N-t)*(m-t)-t^2/4-(N+1)-B) := by grind
  have z := finite_margin (N:=N) (m:=m) (B:=B) la lb hab (by grind) (by grind) p (by grind)
  rw [Rat.min_def] at z
  split at z <;> grind

private theorem no_branch {N m t B H X U G : Rat} {ms : Joins}
    (hn : 25 ≤ N) (ht : 0 ≤ t) (small : 2*t ≤ N)
    (mass : N^2 ≤ 8*(m-t)) (bonus : B ≤ 3*N)
    (nn : 0 ≤ B) (cross : X ≤ total ms prod)
    (valid : ∀ z ∈ ms, ValidJoin t z)
    (cost : H ≤ G + U + B*X) (exactCost : G + total ms (loss (outwardP N m)) = outwardP N m t)
    (near : 1000*(outwardP N m t+U-H) ≤ 200*N^3) : ms=[] := by
  apply Classical.byContradiction
  intro ne
  have s := total_margin (N:=N) (m:=m) (B:=B) (q:=200*N^3) ne
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))) (by
      intro z hz
      obtain ⟨ia,ib,pa,pb,hab⟩ := valid z hz
      exact margin hn ht small mass bonus ia ib pa pb hab)
  change _ < 1000*(total ms (loss (outwardP N m))-B*total ms prod) at s
  have d := Rat.mul_le_mul_of_nonneg_left cross nn
  grind

private theorem budget {h t m N K M D F : Rat} (hn : 25 ≤ N)
    (e : N=h+t) (lo : 0 ≤ t) (hi : t ≤ h)
    (f : F=0 ∨ F=1) (em : 2*m=h*(h+1)+2*t-2*F)
    (r : Radius h F K D M) :
    N^2 ≤ 8*(m-t) ∧ 2*m*M ≤ 3*N ∧ 3*N ≤ 2*m := by
  have a := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h-9 by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 2*h+N by grind) (show 0 ≤ 2*h-N by grind)
  have v := r.dense
  have pm := r.positive
  have z := Rat.mul_le_mul_of_nonneg_right (show h-1 ≤ h-F by grind) pm
  have q := Rat.mul_le_mul_of_nonneg_left (show (h-1)*M ≤ 2 by grind) (show 0 ≤ 2*m by grind)
  refine ⟨by grind,?_,by grind⟩
  have r : 2*m*M ≤ 3*h := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < h-1 by grind)
    grind
  grind
end Medium

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool} {N : Nat}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i r u v : V} {xs : List V}

namespace Medium

private theorem outward_value (s : Selected g N b i) (len : vs.length=N+1)
    (lo : (N:Rat) ≤ 2*width b) (m : Rat) :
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

theorem bill (s : Selected g N b i) (len : vs.length=N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (lo : 2*width b ≥ (N:Rat)) (f : missing b=0 ∨ missing b=1)
    (single : Single vs b)
    (gap : 1000*(2*((N:Rat)+rank b)*(S N (N-hNat b:Nat)+Ksum g.con b+
        ((N:Rat)-width b)*Dsum g.con b i)-Budget.T N (N-hNat b)-
        deduction (width b) ((N:Rat)-width b) (delta b)-Rank.Near.threshold (N+1)) ≤ 200*(N:Rat)^3) :
    ∃ bs, Merged g.con vs (outwardP N (edges A vs).length) b
      (reserve (edges A vs).length (outside vs b)) bs [] := by
  have fit := s.fit
  have r := single.rank_eq
  rw [len] at r
  have h : ((edges A vs).length:Rat) = (N:Rat)+rank b := by grind
  have e := outside_eq b len
  have pn : 25 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr hn
  have he : 2*((edges A vs).length:Rat) =
      width b*(width b+1)+2*outside vs b-2*missing b := by
    rw [h,e]
    unfold missing choose
    grind
  obtain ⟨x,_,y,_,cap,rad⟩ := s.radius
  obtain ⟨mass,bonus,many⟩ := budget pn (by grind : (N:Rat)=width b+outside vs b)
    (by grind) (by grind) f he rad
  have par := Budget.parameters g.nd g.full len (by omega : 10 ≤ N) many
  have sch := outward_schedule (E:=edges A vs) (t:=outside vs b) len (by grind)
  obtain ⟨bs,ms,a⟩ := merged g.con (simple_edges g) par single s.atom sch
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
  have eq : ms=[] := by
    refine no_branch pn (by grind : 0 ≤ outside vs b) (by grind) mass bonus pb a.cross_le
      a.bill.valid weak a.bill.exactCost ?_
    rw [outward_value s len lo]
    unfold U
    rw [e,h]
    unfold base
    unfold deduction at gap
    grind
  subst ms
  exact ⟨bs,a⟩

theorem ordinary_strict (g : Census.Valid A vs) (len : vs.length=N+1)
    (single : Single vs b) (hp : 8 ≤ b.ports.length) (ht : 6+b.ports.length ≤ N+1)
    (half : N+1 ≤ 2*b.ports.length)
    (ch : Chain b r xs) (h : Hole b u v) (ru : r ≠ u) (rv : r ≠ v)
    (sc : Census.HT g ≤ outwardP N (edges A vs).length (outside vs b) +
      rootScore g.con vs b (reserve (edges A vs).length (outside vs b)) r) :
    Census.HT g < actual (N+1) (.D b.ports.length) := by
  rw [actual,dite_eq_left (show 4 ≤ b.ports.length by omega)]
  suffices e : Census.HT g < Rank.value (N+1:Nat) (.D b.ports.length) by
    have z := lower_D (p:=b.ports.length) (n:=N+1) (by omega) (by omega)
    exact (fun {a b c : Rat} (ab : a < b) (bc : b ≤ c) => (by grind : a < c)) e (z _)
  have size := outside_eq b len
  unfold width at size
  let p := (b.ports.length:Rat)
  let t := outside vs b
  let m := ((edges A vs).length:Rat)
  have lp : 8 ≤ p := Rat.natCast_le_natCast.mpr hp
  have lt : 6 ≤ t := by have := Rat.natCast_le_natCast.mpr ht; unfold t; grind
  have tp : t ≤ p := by have := Rat.natCast_le_natCast.mpr half; unfold p t; grind
  have mass : 2*m=p*(p-1)+2*t-2 := by
    have eq := single.rank_eq
    rw [len] at eq
    have miss := h.missing
    unfold choose width at miss
    unfold m p t
    grind
  have slack : 7 ≤ reserve m t := by
    have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ p-8 by grind)
    unfold reserve
    grind
  have cap := h.root_le_poly g.con (simple_edges g) lp
    (vs:=vs) (show 0 ≤ t by grind) tp slack ch.root ru rv
  exact ordinary_score lp lt (by unfold t; grind) mass cap sc


theorem families (g : Census.Valid A vs) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) (single : Single vs b)
    (hp : 8 ≤ b.ports.length) (ht : 6+b.ports.length ≤ N+1)
    (half : N+1 ≤ 2*b.ports.length) (third : 3*b.ports.length ≤ 2*(N+1))
    (f : missing b=0 ∨ missing b=1) {bs : List (Piece (edges A vs))}
    (a : Merged g.con vs (outwardP N (edges A vs).length) b
      (reserve (edges A vs).length (outside vs b)) bs []) : Census.InFamilies A vs (N+1) := by
  have adm : Rank.SmallOrder.admitted (N+1) (.L b.ports.length) ∧
      Rank.SmallOrder.admitted (N+1) (.D b.ports.length) := by
    simp [Rank.SmallOrder.admitted,Rank.SmallOrder.valid,Rank.SmallOrder.entry,Rank.Valid,Rank.Band]
    split <;> omega
  obtain ⟨r,xs,ch⟩ := a.tight rfl
  rcases f with z|one
  · refine ⟨.L b.ports.length,adm.1,?_⟩
    have model := clique_chain g ch (by omega) (zero_missing g b z)
    rw [len] at model
    exact model
  refine ⟨.D b.ports.length,adm.2,?_⟩
  change Census.IsModel A vs (N+1) b.ports.length true
  rw [← len]
  obtain ⟨u,hu,v,hv,ne,core⟩ := one_missing g b one
  by_cases ru : r=u
  · subst r
    apply chain_model g ch hv (Ne.symm ne) true
    intro x hx y hy xy
    have := core x hx y hy xy
    grind
  by_cases rv : r=v
  · subst r
    apply chain_model g ch hu ne true
    intro x hx y hy xy
    simpa using core x hx y hy xy
  have h : Hole b u v := by
    refine ⟨hu,hv,ne,one,?_⟩
    intro x hx y hy xy
    rw [link_eq g b hx hy xy]
    have := core x hx y hy xy
    split <;> split <;> grind
  have e := a.bill.exactCost
  have cap := route_bound g.con g.nd g.full b bs _ a.cover a.advantage
  rw [chain_charge g.con single ch] at cap
  change Census.HT g ≤ _ at cap
  change total bs (routed (hittingTime g.con) vs)+0 = _ at e
  rw [Rat.add_zero] at e
  rw [e] at cap
  have lt := ordinary_strict g len single hp ht half ch h ru rv cap
  have cmp : actual (N+1) (.D b.ports.length) ≤ Rank.Near.threshold (N+1) := by
    unfold Rank.Near.threshold
    by_cases eq : b.ports.length = Rank.SmallOrder.outside (N+1) (Rank.SmallOrder.K (N+1))
    · rw [eq]; grind
    exact Rat.le_of_lt ((actual_ranking (N+1) (by omega)).2.2.2.2.2 _ adm.2 eq)
  grind
end Medium

theorem medium_forest (s : Selected g N b i) (len : vs.length=N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (lo : 2*width b ≥ (N:Rat)) (hi : 3*width b+1 ≤ 2*(N:Rat))
    (f : missing b=0 ∨ missing b=1) (eq : ((edges A vs).length:Rat)-N-rank b=0)
    (gap : 1000*(2*((N:Rat)+rank b)*(S N (N-hNat b:Nat)+Ksum g.con b+
        ((N:Rat)-width b)*Dsum g.con b i)-Budget.T N (N-hNat b)-
        deduction (width b) ((N:Rat)-width b) (delta b)-Rank.Near.threshold (N+1)) < 160*(N:Rat)^3) :
    Census.InFamilies A vs (N+1) := by
  have single : Single vs b := by
    refine ⟨g.nd,g.full,?_⟩
    rw [len]
    grind
  obtain ⟨bs,a⟩ := Medium.bill s len hn high lo f single (by
    have := Rat.pow_nonneg (n:=3) (Rat.natCast_nonneg (a:=N))
    grind)
  have pn := Rat.natCast_le_natCast.mpr hn
  unfold width at lo hi
  exact Medium.families g len high single
    (Rat.natCast_le_natCast.mp (by grind)) (Rat.natCast_le_natCast.mp (by grind))
    (Rat.natCast_le_natCast.mp (by grind)) (Rat.natCast_le_natCast.mp (by grind)) f a

#print axioms medium_forest
end Lollipop.Assembly
