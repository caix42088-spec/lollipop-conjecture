/-
  In the medium interval the representative is sufficiently dense
  to pay for each unit of exterior cycle rank.
-/
import AssemblyLarge
import ExtraCharge
namespace Lollipop.Assembly
open Network Local Graph
set_option maxHeartbeats 2400000

private theorem shortband_arithmetic {N h A m t K D M : Rat}
    (hn : 25 ≤ N) (lo : 52*N ≤ 100*h) (hi : 100*h ≤ 64*N)
    (f : A=0 ∨ A=1) (tot : choose h-A ≤ m-N) (eq : t=N-h)
    (r : Radius h A K D M) :
    246*N^2 < 2000*(m-N) ∧ 2000*(S N t+K+t*D) ≤ 185*N^3 := by
  have c := Rat.mul_nonneg (show 0 ≤ 100*h-52*N by grind)
      (show 0 ≤ 100*h+52*N-100 by grind)
  have n := Rat.mul_nonneg (show 0 ≤ N-25 by grind) (show 0 ≤ N by grind)
  constructor
  · unfold choose at tot
    grind
  have z := Rat.mul_le_mul_of_nonneg_right (show 2 ≤ h-A by grind) r.positive
  have u := r.dense
  have v := Rat.mul_le_mul_of_nonneg_right (show A ≤ 1 by grind) r.positive
  have d := r.Dcap
  have k := r.Kcap
  have td := Rat.mul_le_mul_of_nonneg_left (show D ≤ 3 by grind) (show 0 ≤ t by grind)
  have q₁ := Rat.mul_nonneg (show 0 ≤ 24*N-50*t by grind) (show 0 ≤ 102*N-100*t by grind)
  have q₂ := Rat.mul_le_mul_of_nonneg_left (show 2500*(t+1)*(t+2+3*(N-t)) ≤
      (24*N+50)*(102*N+100) by grind) (show 0 ≤ t by grind)
  have q₃ := Rat.mul_nonneg (show 0 ≤ 24*N-50*t by grind)
    (Rat.mul_nonneg (show 0 ≤ 24*N+50 by grind) (show 0 ≤ 102*N+100 by grind))
  have q := Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (show 0 ≤ N by grind)) (show 0 ≤ N-25 by grind)
  have := sixS N t
  grind

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool} {N : Nat}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V}

theorem shortband_gain (s : Selected g N b i) (_len : vs.length=N+1) (hn : 25 ≤ N)
    (lo : 52*(N:Rat) ≤ 100*width b) (hi : 100*width b ≤ 64*(N:Rat))
    (f : missing b=0 ∨ missing b=1) :
    246*(N:Rat)^2 < 2000*(((edges A vs).length:Rat)-N) ∧
    2000*(S N (N-hNat b:Nat)+Ksum g.con b+((N:Rat)-width b)*Dsum g.con b i) ≤ 185*(N:Rat)^3 := by
  have fit := s.fit
  have w := width_count s.atom
  have nat : hNat b ≤ N := Rat.natCast_le_natCast.mp (by rw [← w]; exact fit)
  have diff := congrArg (fun j : Nat => (j:Rat)) (Nat.add_sub_of_le nat)
  have eq : ((N-hNat b:Nat):Rat) = (N:Rat)-width b := by grind
  obtain ⟨_,_,_,_,_,r⟩ := s.radius
  rw [eq]
  exact shortband_arithmetic (Rat.natCast_le_natCast.mpr hn) lo hi f
    (by have h := s.total; unfold missing; grind) rfl r

#print axioms shortband_gain
end Lollipop.Assembly


namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2400000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V}
variable {B : Piece E} {D : Law} {bs : List (Piece E)} {a : Entry}
variable {A : V → V → Bool} {N : Nat}


namespace ShortBand
theorem margin {N j K D B z : Rat} (hn : 25 ≤ N) (hj : 2 ≤ j) (fit : j ≤ N)
    (cap : z ≤ choose j) (extra : z ≤ 5)
    (hk : 12*K ≤ j*(j+1)*(j+2)) (hd : 6*D ≤ j*(j+2))
    (hb : B = surplus N j K D) (whole : j=2 ∨ j=3 ∨ j=4 ∨ 5 ≤ j) :
    4*N*(z+1) ≤ 5*B := by
  have h := sixS N j
  have half : S N j ≤ 2*B := by
    rw [hb]
    exact Reduction.half_budget hj (by grind) hk hd h
  rcases whole with eq|eq|eq|hi
  · subst j
    have le := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ N by grind)
    have t := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ N-2 by grind)
    unfold choose at le
    unfold surplus at hb
    grind
  · subst j
    have le := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ N by grind)
    have t := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ N-3 by grind)
    unfold choose at le
    unfold surplus at hb
    grind
  · subst j
    have le := Rat.mul_le_mul_of_nonneg_left extra (show 0 ≤ N by grind)
    have t := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ N-4 by grind)
    unfold surplus at hb
    grind
  · have f := Rat.mul_nonneg (show 0 ≤ j by grind) (show 0 ≤ 3*N-2*j-10 by grind)
    have e := Rat.mul_nonneg (show 0 ≤ j-5 by grind)
      (show 0 ≤ 3*N*j-2*j^2-10*j+18*N-48 by grind)
    have t := Rat.mul_le_mul_of_nonneg_right extra (show 0 ≤ N by grind)
    grind

theorem secondary_loss {N z L B : Rat} (hn : 25 ≤ N) (hz : 0 ≤ z)
    (hc : 246*N^2 < 2000*L)
    (hb : 4*N*(z+1) ≤ 5*B) : 196*(z+1)*N^3 ≤ 2000*L*B := by
  have e := Rat.mul_pos (by grind : 0 < N) (by grind : 0 < z+1)
  have f := Rat.mul_lt_mul_of_pos_right hc (show 0 < B by grind)
  have g := Rat.mul_le_mul_of_nonneg_left hb (Comparison.square N)
  have q := Rat.mul_pos (Rat.pow_pos (n:=3) (by grind : 0 < N)) (by grind : 0 < z+1)
  grind

theorem one_loss (con : Connected E) {b : Piece E} (atom : Atom b) (u : Estimate b)
    (big : 2 ≤ width b) (fit : width b ≤ (N:Rat)) (hn : 25 ≤ (N:Rat))
    (cap : rank b ≤ choose (width b)) (sp : rank b ≤ 5)
    (cyc : 246*(N:Rat)^2 < 2000*((E.length:Rat)-N))
    (order : D.N = N) (q : D.q=2*(E.length:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j) (pr : 0 < rank b) :
    196*(rank b+1)*(N:Rat)^3 ≤ 1000*(D.P (width b)-value D b u) := by
  obtain ⟨k,⟨i,hi,d⟩,_⟩ := canonical_sums con u
  have hk := kirchhoff_cycle con atom big
  have hd := row_cycle con atom big hi
  rw [← k] at hk
  rw [← d] at hd
  have step : width b = 2 ∨ width b = 3 ∨ width b = 4 ∨ 5 ≤ width b := by
    rw [width_count atom]
    rw [width_count atom] at big
    have h : 2 ≤ hNat b := Rat.natCast_le_natCast.mp big
    have k : hNat b=2 ∨ hNat b=3 ∨ hNat b=4 ∨ 5 ≤ hNat b := by omega
    rcases k with e|e|e|e
    · rw [e]; exact .inl rfl
    · rw [e]; exact .inr (.inl rfl)
    · rw [e]; exact .inr (.inr (.inl rfl))
    · right;right;right; exact Rat.natCast_le_natCast.mpr e
  have m := margin hn big fit cap sp hk hd rfl step
  have ex := secondary_loss hn (Rat.le_of_lt pr) cyc m
  have hf := Reduction.half_budget big (show 0 ≤ (N:Rat)-width b by grind) hk hd (sixS N (width b))
  have t := T_cap N (hNat b) (Rat.natCast_le_natCast.mp (by rw [← width_count atom];exact fit))
  rw [← width_count atom] at t
  have dpos : 0 ≤ u.δ*(choose (width b+1)+((N:Rat)-width b)*width b) := by
    have h := Rat.mul_nonneg (show 0 ≤ (N:Rat)-width b by grind) (show 0 ≤ width b by grind)
    have l := Rat.mul_nonneg (show 0 ≤ width b+1 by grind) (show 0 ≤ width b by grind)
    apply Rat.mul_nonneg (Rat.le_of_lt u.positive)
    unfold choose;grind
  have v := Rat.mul_le_mul_of_nonneg_left hf (Rat.natCast_nonneg (a:=N))
  have w := path (hNat b)
  rw [← width_count atom] at w
  unfold surplus at ex
  rw [w,value,base,order,q]
  grind

theorem total_loss (l : List Charge) (z : Rat)
    (high : 0 < rankSum l) (r : 0 ≤ z)
    (ok : ∀ c ∈ l, 196*(c.rank+1)*z ≤ 1000*c.gap) :
    196*(rankSum l+1)*z ≤ 1000*debt l := by
  induction l with
  | nil => simp [rankSum] at high
  | cons c cs ih =>
    have h := ok c List.mem_cons_self
    rw [rankSum,debt]
    cases cs with
    | nil => simp [rankSum,debt] <;> grind
    | cons d ds =>
      have a := d.positive
      have nn := rank_nonneg ds
      have f := ih (by rw [rankSum];grind) (fun x hx => ok _ (List.mem_cons_of_mem _ hx))
      grind

theorem residual_cost (g : Census.Valid A vs) {bs : List (Piece (edges A vs))}
    (tr : Tree (E:=edges A vs) D vs bs a) (_cov : Covers bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (c : Charge) (hc : c ∈ a.log)
    (hn : 25 ≤ (N:Rat))
    (cyc : 246*(N:Rat)^2 < 2000*(((edges A vs).length:Rat)-N))
    (sp : rankSum a.log-c.rank ≤ 5) (pos : 0 < rankSum a.log-c.rank) :
    196*(rankSum a.log-c.rank+1)*(N:Rat)^3 ≤ 1000*(debt a.log-c.gap) := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  have found := (assemble hit g.con par tr).found
  obtain ⟨l,r,e⟩ := List.append_of_mem hc
  have eq1 : rankSum (l++r)=rankSum a.log-c.rank := by
    rw [e,append_rank,append_rank,rankSum];grind
  have eq2 : debt (l++r)=debt a.log-c.gap := by
    rw [e,append_debt,append_debt,debt];grind
  rw [← eq1,← eq2]
  apply total_loss _ _ (by grind) (Rat.pow_nonneg Rat.natCast_nonneg)
  intro q h
  have hr := rank_le h
  have h' : q ∈ a.log := by
    rw [e];simp only [List.mem_append,List.mem_cons] at h ⊢;grind
  obtain ⟨b,hb,u,atb,dd,diam,lg,fit,re,cap,loss,_⟩ := found q h'
  have := q.positive
  rw [re,loss]
  exact one_loss g.con atb u lg (by grind) hn cap (by grind) cyc order par.edges path (by grind)

end ShortBand

theorem shortband_penalty (g : Census.Valid A vs) {bs : List (Piece (edges A vs))}
    {b : Piece (edges A vs)} {i : V}
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (s : Selected g N b i)
    (hn : 25 ≤ (N:Rat))
    (cyc : 246*(N:Rat)^2 < 2000*(((edges A vs).length:Rat)-N))
    (sp : ((edges A vs).length:Rat)-N-rank b ≤ 5)
    (pos : 0 < ((edges A vs).length:Rat)-N-rank b) :
    let h := width b
    let t := (N:Rat)-h
    let m := ((edges A vs).length:Rat)
    let u := m-N-rank b
    1000*Census.HT g ≤
      1000*(2*m*(S N ((N-hNat b:Nat):Rat)+Ksum g.con b+t*Dsum g.con b i) -
       Budget.T N (N-hNat b)-deduction h t (delta b)) - 196*(u+1)*(N:Rat)^3 := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  obtain ⟨big,ranks⟩ := block_loss hit g.con par tr cov full
  obtain ⟨c,hc,u,hd,cr,cg⟩ := listed tr mem s.large
  have tax := ShortBand.residual_cost g tr cov par full order path c hc hn cyc (by grind) (by grind)
  obtain ⟨eq,⟨j,hj,eq'⟩,maxi⟩ := canonical_sums g.con u
  have r : u.D = Dsum g.con b i := by
    have l := s.maximum j hj
    have z := maxi i s.root
    unfold Dsum at *
    grind
  have ke : u.K = Ksum g.con b := eq
  rw [value,base,hd,order,r,ke] at cg
  have hs := path (hNat b)
  rw [← width_count s.atom] at hs
  have fit := s.fit
  rw [width_count s.atom] at fit
  have fl : hNat b ≤ N := Rat.natCast_le_natCast.mp fit
  have sym := Budget.symmetric (hNat b) (N-hNat b)
  rw [Nat.add_sub_of_le fl] at sym
  have t : ((N-hNat b:Nat):Rat) = (N:Rat)-width b := by
    have := congrArg (fun j : Nat => (j:Rat)) (Nat.add_sub_of_le fl)
    rw [width_count s.atom];grind
  have ss : S N N-S N (width b) = S N ((N-hNat b:Nat):Rat) := by
    rw [t]
    unfold S
    rw [← sum_symmetry]
    grind
  have mul := congrArg (fun x => D.q*x) ss
  change Census.HT g + debt a.log ≤ D.P D.N at big
  rw [order,path] at big
  have q := par.edges
  dsimp only
  unfold deduction
  rw [hs] at cg
  rw [q] at cg big mul
  rw [cr,ranks,order] at tax
  grind

#print axioms shortband_penalty


end Lollipop.Assembly




