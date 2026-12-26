import ExtraCharge
import TinyCheck
import ShortCost

namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V}
variable {D : Law} {a : Entry} {A : V → V → Bool} {N : Nat}

namespace Residual

theorem add_loss (l : List Charge) (w : Rat)
    (ok : ∀ c ∈ l, w*c.rank ≤ 100*c.gap) :
    w*rankSum l ≤ 100*debt l := by
  induction l with
  | nil => simp [rankSum,debt] <;> grind
  | cons c cs ih =>
    have h := ok c List.mem_cons_self
    have t := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    rw [rankSum,debt]
    grind

theorem short_loss (con : Connected E) {b : Piece E} (atom : Atom b) (u : Estimate b)
    (eu : u.δ=delta b) (big : 2 ≤ width b) (fit : width b ≤ (N:Rat))
    (cap : rank b ≤ choose (width b)) (order : D.N = N) (q : D.q=2*(E.length:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (hn : 9 ≤ N) (dense : 3*(N:Rat) ≤ 2*(E.length:Rat))
    (rules : 11 ≤ N ∨ (N=9 ∧ rank b≤1 ∧ 15≤(E.length:Rat)) ∨
      (N=10 ∧ 20≤(E.length:Rat)) ∨ (N=10 ∧ rank b≤1 ∧ 17≤(E.length:Rat)))
    (sp : rank b ≤ 2) :
    (factor N:Rat)*(E.length:Rat)*N*rank b ≤ 100*(D.P (width b)-value D b u) := by
  obtain ⟨k,⟨i,hi,d⟩,_⟩ := canonical_sums con u
  have hk := kirchhoff_cycle con atom big
  have hd := row_cycle con atom big hi
  rw [← k] at hk
  rw [← d] at hd
  have dd : 2 ≤ u.δ := by rw [eu,delta,Rat.max_def]; split <;> grind
  rw [width_count atom] at hk hd big fit cap
  have tax := short_cost N (hNat b) hn (Rat.natCast_le_natCast.mp big)
    (Rat.natCast_le_natCast.mp fit) dense rules cap sp hk hd dd
  have eq : (factor N:Rat) = if N=9 then (245:Rat) else if N=10 then 260 else 250 := by
    unfold factor
    split <;> (repeat first | split)
    all_goals grind
  rw [eq,value,base,width_count atom,path,order,q]
  unfold surplus deduction at tax
  grind

end Residual

theorem residual_penalty (g : Census.Valid A vs) {bs : List (Piece (edges A vs))}
    {b : Piece (edges A vs)} {i : V}
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (s : Selected g N b i)
    (hn : 9 ≤ N) (dense : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat))
    (rules : 11 ≤ N ∨
      (N=9 ∧ ((edges A vs).length:Rat)-N-rank b ≤ 1 ∧ 15 ≤ ((edges A vs).length:Rat)) ∨
      (N=10 ∧ 20 ≤ ((edges A vs).length:Rat)) ∨
      (N=10 ∧ ((edges A vs).length:Rat)-N-rank b ≤ 1 ∧ 17 ≤ ((edges A vs).length:Rat)))
    (sp : ((edges A vs).length:Rat)-N-rank b ≤ 2)
    (_pos : 0 < ((edges A vs).length:Rat)-N-rank b) :
    let h := width b
    let t := (N:Rat)-h
    let m := ((edges A vs).length:Rat)
    let z := m-N-rank b
    100*Census.HT g ≤
      100*(2*m*(S N N-surplus N h (Ksum g.con b) (Dsum g.con b i))-
       Budget.T N N+(Budget.T N (hNat b)-deduction h t (delta b))) -
      (Residual.factor N:Rat)*m*N*z := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  obtain ⟨big,ranks⟩ := block_loss hit g.con par tr cov full
  obtain ⟨c,hc,u,hd,cr,cg⟩ := listed tr mem s.large
  have found := (assemble hit g.con par tr).found
  obtain ⟨l,r,e⟩ := List.append_of_mem hc
  have eq1 : rankSum (l++r)=((edges A vs).length:Rat)-N-rank b := by
    rw [e,append_rank,rankSum] at ranks
    rw [append_rank]
    grind
  have eq2 : debt (l++r)=debt a.log-c.gap := by
    rw [e,append_debt,append_debt,debt]; grind
  have tax : (Residual.factor N:Rat)*((edges A vs).length:Rat)*N*rankSum (l++r)
      ≤ 100*debt (l++r) := by
    apply Residual.add_loss
    intro x hx
    have hr := rank_le hx
    have h' : x ∈ a.log := by
      rw [e];simp only [List.mem_append,List.mem_cons] at hx ⊢; grind
    obtain ⟨d,_,v,atb,dd,_,lg,fit,re,cap,loss,_⟩ := found x h'
    rw [re,loss]
    apply Residual.short_loss g.con atb v dd lg (by grind) cap order par.edges path hn dense
    · grind
    · grind
  rw [eq1,eq2] at tax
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
  change Census.HT g + debt a.log ≤ D.P D.N at big
  rw [order,path] at big
  rw [hs] at cg
  rw [par.edges] at cg big
  dsimp only
  unfold deduction surplus
  grind

#print axioms residual_penalty


end Lollipop.Assembly

