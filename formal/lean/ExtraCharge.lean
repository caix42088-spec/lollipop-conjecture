import AssemblyLarge
import RankNearLoss
/- Every actual non-bridge piece has an entry in the ledger. A large
   representative with little surplus elsewhere can be tested against
   the entire ledger, not just against the average rank loss. -/
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2400000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V}
variable {B : Piece E} {D : Law} {bs : List (Piece E)} {a : Entry}
variable {A : V → V → Bool} {N : Nat}

def Listed (D : Law) (a : Entry) (b : Piece E) : Prop :=
  ∃ c ∈ a.log, ∃ u : Estimate b, u.δ = delta b ∧ c.rank = rank b ∧
    c.gap = D.P (width b) - value D b u

omit [DecidableEq V] in
theorem pack_log {cs : List (Child E)} {c : Child E} {q : Charge}
    (h : c ∈ cs) (m : q ∈ c.2.log) : q ∈ (pack (entries cs)).log := by
  induction cs with
  | nil => simp at h
  | cons x cs ih =>
    change q ∈ x.2.log ++ (pack (entries cs)).log
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (ih h)

theorem listed (tr : Tree D vs bs a) (hb : B ∈ bs) (big : 2 ≤ width B) :
    Listed D a B := by
  induction tr with
  | leaf => simp at hb
  | fork _ _ fit p q =>
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨c,hc,u,h⟩ := p h
      exact ⟨c,List.mem_append_left _ hc,u,h⟩
    · obtain ⟨c,hc,u,h⟩ := q h
      exact ⟨c,List.mem_append_right _ hc,u,h⟩
  | bridge _ cut fit ih =>
    rcases List.mem_cons.mp hb with rfl|h
    · rw [width,cut.ports] at big
      simp at big;grind
    · obtain ⟨c,hc,u,r⟩ := ih h
      exact ⟨c,hc,u,r⟩
  | @block cs b root is _ ports same u atom deduct large positive sparse diam fit ih =>
    rcases List.mem_cons.mp hb with eq|h
    · subst B
      exact ⟨_,List.mem_cons_self,u,deduct,rfl,rfl⟩
    · obtain ⟨v,hv,hb'⟩ := List.mem_flatMap.mp h
      obtain ⟨c,hc,w,r⟩ := ih v hv hb'
      exact ⟨c,List.mem_cons_of_mem _ (pack_log hv hc),w,r⟩

omit [DecidableEq V] in
theorem margin {N j K D B z : Rat} (hn : 240 ≤ N) (hj : 2 ≤ j) (fit : j ≤ N)
    (cap : z ≤ choose j) (extra : z ≤ 24)
    (hk : 12*K ≤ j*(j+1)*(j+2)) (hd : 6*D ≤ j*(j+2))
    (hb : B = surplus N j K D) (whole : j ≤ 12 ∨ 13 ≤ j) :
    19*N*(z+1) ≤ 30*B := by
  have h := sixS N j
  have pos := Rat.mul_pos (Rat.mul_pos (by grind : 0 < j) (by grind : 0 < j+1)) (show 0 < j+2 by grind)
  rcases whole with hi|hi
  · have bound := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ N-j by grind)
    apply Rank.Near.short_block hn hj hi
    · unfold choose at cap;grind
    · unfold surplus at hb;grind
  · have half : S N j ≤ 2*B := by
      rw [hb]
      exact Reduction.half_budget hj (by grind) hk hd h
    have f := Rat.mul_nonneg (show 0 ≤ j by grind) (show 0 ≤ 3*N-2*j by grind)
    have e := Rat.mul_nonneg (show 0 ≤ j-13 by grind)
      (show 0 ≤ 3*N*j-2*j^2+42*N-26*j-336 by grind)
    have t := Rat.mul_le_mul_of_nonneg_left extra (show 0 ≤ N by grind)
    grind

theorem one_loss (con : Connected E) {b : Piece E} (atom : Atom b) (u : Estimate b)
    (big : 2 ≤ width b) (fit : width b ≤ (N:Rat)) (hn : 240 ≤ (N:Rat))
    (cap : rank b ≤ choose (width b)) (sp : rank b ≤ 24)
    (cyc : 268*(N:Rat)^2 < 2000*((E.length:Rat)-N))
    (order : D.N = N) (q : D.q=2*(E.length:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j) (pr : 0 < rank b) :
    169*(rank b+1)*(N:Rat)^3 ≤ 1000*(D.P (width b)-value D b u) := by
  obtain ⟨k,⟨i,hi,d⟩,_⟩ := canonical_sums con u
  have hk := kirchhoff_cycle con atom big
  have hd := row_cycle con atom big hi
  rw [← k] at hk
  rw [← d] at hd
  have step : width b ≤ 12 ∨ 13 ≤ width b := by
    rw [width_count atom]
    rcases Nat.lt_or_ge (hNat b) 13 with l|l
    · left; have := Rat.natCast_le_natCast.mpr (show hNat b ≤ 12 by omega);grind
    · right;have := Rat.natCast_le_natCast.mpr l;grind
  have m := margin hn big fit cap sp hk hd rfl step
  have ex := Rank.Near.secondary_loss hn (Rat.le_of_lt pr) cyc m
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

omit [DecidableEq V] in
theorem rank_le {q : Charge} {l : List Charge} (h : q ∈ l) : q.rank ≤ rankSum l := by
  induction l with
  | nil => simp at h
  | cons c cs ih =>
    rw [rankSum]
    rcases List.mem_cons.mp h with rfl|h
    · have := rank_nonneg cs;grind
    · have := c.positive; have := ih h;grind

omit [DecidableEq V] in
theorem total_loss (l : List Charge) (z : Rat)
    (high : 0 < rankSum l) (r : 0 ≤ z)
    (ok : ∀ c ∈ l, 169*(c.rank+1)*z ≤ 1000*c.gap) :
    169*(rankSum l+1)*z ≤ 1000*debt l := by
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
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (c : Charge) (hc : c ∈ a.log)
    (hn : 240 ≤ (N:Rat))
    (cyc : 268*(N:Rat)^2 < 2000*(((edges A vs).length:Rat)-N))
    (sp : rankSum a.log-c.rank ≤ 24) (pos : 0 < rankSum a.log-c.rank) :
    169*(rankSum a.log-c.rank+1)*(N:Rat)^3 ≤ 1000*(debt a.log-c.gap) := by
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

theorem total_penalty (g : Census.Valid A vs) {bs : List (Piece (edges A vs))}
    {b : Piece (edges A vs)} {i : V}
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (s : Selected g N b i)
    (hn : 240 ≤ (N:Rat))
    (cyc : 268*(N:Rat)^2 < 2000*(((edges A vs).length:Rat)-N))
    (sp : ((edges A vs).length:Rat)-N-rank b ≤ 24)
    (pos : 0 < ((edges A vs).length:Rat)-N-rank b) :
    let h := width b
    let t := (N:Rat)-h
    let m := ((edges A vs).length:Rat)
    let u := m-N-rank b
    1000*Census.HT g ≤
      1000*(2*m*(S N ((N-hNat b:Nat):Rat)+Ksum g.con b+t*Dsum g.con b i) -
       Budget.T N (N-hNat b)-deduction h t (delta b)) - 169*(u+1)*(N:Rat)^3 := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  obtain ⟨big,ranks⟩ := block_loss hit g.con par tr cov full
  obtain ⟨c,hc,u,hd,cr,cg⟩ := listed tr mem s.large
  have tax := residual_cost g tr cov par full order path c hc hn cyc (by grind) (by grind)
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
#print axioms one_loss
#print axioms total_penalty
end Lollipop.Assembly
