import AssemblyPrecise
import Perturb
import SmallNeighbours

/-! Simultaneous sharp and basic representatives for every order at
    least nine, without a hypothesis on the number of edges. -/
namespace Lollipop.Assembly
open Network Local Graph Blocks Reprice
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
private theorem short_widen {ell H L P p cost bound : Rat}
    (h : ell*H ≤ ell*P-L*(p-cost)) (l : 0 ≤ L) (le : cost ≤ bound) :
    ell*H ≤ ell*P-L*(p-bound) := by
  have := Rat.mul_le_mul_of_nonneg_left le l
  grind

theorem short_case {N : Nat} (g : Census.Valid A vs) (len : vs.length = N+1)
    (hn : 8 ≤ N) (hs : N ≤ 9) (bot : Short.bottom N ≤ (edges A vs).length) :
    let q := 2*((edges A vs).length:Rat)
    let D := Short.shortLaw hn (by omega) bot
    ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree D vs bs a ∧
      Covers bs ∧ a.size = (N:Rat) ∧ rankSum a.log = ((edges A vs).length:Rat)-N ∧
      Census.HT g + total bs (Reprice.gap (Census.time g) D) ≤ Budget.P N q N ∧
      Census.HT g + debt a.log ≤ Budget.P N q N ∧
      ∃ b ∈ bs, ∃ i, Precise g N b i := by
  let q := 2*((edges A vs).length:Rat)
  let D := Short.shortLaw hn (by omega) bot
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  have par := Short.shortParameters g len hn (by omega) bot
  have simpG := simple_edges g
  have n := Rat.natCast_le_natCast.mpr (show N+1 ≤ (edges A vs).length by unfold Short.bottom at bot; split at bot <;> omega)
  have cyclic : (N:Rat) < ((edges A vs).length:Rat) := by grind
  have l : 0 ≤ ((edges A vs).length:Rat)-N := by grind
  obtain ⟨bs,a,tr,cov,sz⟩ := decomposition g.con simpG (automatic g.con simpG) par
  obtain ⟨loss,ranks⟩ := block_loss hit g.con par tr cov sz
  obtain ⟨sharp,b,hb,⟨atom,big,pos,cap,u,ded,_⟩,fit,lo,hi,bound⟩ :=
    choose_actual hit g.con par tr cov sz cyclic
  change width b ≤ (N:Rat) at fit
  change rank b ≤ ((edges A vs).length:Rat)-N at lo
  obtain ⟨ke,⟨i,mem,row⟩,mx⟩ := canonical_sums g.con u
  refine ⟨bs,a,tr,cov,sz,ranks,sharp,loss,b,hb,i,?_,?_⟩
  · have k := kirchhoff_cycle g.con atom big
    have d := row_cycle g.con atom big mem
    rw [row] at mx
    refine ⟨atom,no_cut atom,big,fit,pos,rank_count atom pos,cap,lo,hi,mem,mx,k,d,
      fun _ hx _ hy => diameter g.con atom big hx hy,?_,?_⟩
    · intro M h
      exact ⟨kirchhoff_cap g.con simpG b _ mem M h,row_cap g.con b _ mem M (h _ mem)⟩
    · have hd : 0 ≤ delta b := by rw [delta,Rat.max_def]; split <;> grind
      have rep := short_widen bound l (actual_basic g atom u ded D fit)
      rw [ke,row,width_count atom] at rep
      rw [width_count atom] at big fit k d
      exact numeric_of_bound big fit hd pos lo k d rep
  · intro K D' p lk ld ck cd
    have edges_le : width b+1 ≤ ((edges A vs).length:Rat) := by grind
    exact short_widen bound l (actual_improved g atom big u ded D fit edges_le p
      (by rw [ke]; exact lk) (by rw [row]; exact ld) ck cd)





omit [DecidableEq V] in
theorem short_bottom {N : Nat} (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 8 ≤ N) (hs : N ≤ 9) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    Short.bottom N ≤ (edges A vs).length := by
  have no : ¬ Perturb.exceptional N (edges A vs).length := by
    intro h
    classical
    have lt := Perturb.exclude g len h
    grind
  unfold Perturb.exceptional at no
  by_cases e : N=8
  · subst N
    have nine := Short.nine_bound g len high
    change 10 ≤ (edges A vs).length
    omega
  have t := Short.wiener_cut g len hn (by omega) high
  have e : N=9 := by omega
  subst N
  change 9 < (edges A vs).length at t
  change 12 ≤ (edges A vs).length
  omega

theorem short_precise {N : Nat} (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 8 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    let q := 2*((edges A vs).length:Rat)
    ∃ D : Law, Parameters (edges A vs) vs D ∧ D.N=(N:Rat) ∧
      (∀ j : Nat, D.P j = D.q*S N j-Budget.T N j) ∧
      ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree D vs bs a ∧
        Covers bs ∧ a.size = D.N ∧ rankSum a.log = ((edges A vs).length:Rat)-N ∧
        Census.HT g + total bs (Reprice.gap (Census.time g) D) ≤ Budget.P N q N ∧
        Census.HT g + debt a.log ≤ Budget.P N q N ∧ ∃ b ∈ bs, ∃ i, Precise g N b i := by
  by_cases h : 10 ≤ N
  · have dense := Short.dense_eleven g len h high
    exact ⟨_,Budget.parameters g.nd g.full len h dense,rfl,fun j => P_exact N j _,
      precise_reduction g len h dense⟩
  have bot := short_bottom g len hn (by omega) high
  exact ⟨_,Short.shortParameters g len hn (by omega) bot,rfl,fun j => P_exact N j _,
    short_case g len hn (by omega) bot⟩

theorem short_reduction {N : Nat} (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 8 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    let q := 2*((edges A vs).length:Rat)
    ∃ D : Law, Parameters (edges A vs) vs D ∧ D.N=(N:Rat) ∧
      (∀ j : Nat, D.P j = D.q*S N j-Budget.T N j) ∧
      ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree D vs bs a ∧
        Covers bs ∧ a.size = D.N ∧ rankSum a.log = ((edges A vs).length:Rat)-N ∧
        Census.HT g + debt a.log ≤ Budget.P N q N ∧ ∃ b ∈ bs, ∃ i, Selected g N b i := by
  obtain ⟨D,par,order,path,bs,a,tr,cov,sz,rk,_,loss,b,hb,i,p⟩ := short_precise g len hn high
  exact ⟨D,par,order,path,bs,a,tr,cov,sz,rk,loss,b,hb,i,p.selected⟩

#print axioms short_precise
#print axioms short_reduction
end Lollipop.Assembly
