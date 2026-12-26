import SmallSparse
namespace Lollipop.Assembly.Short
open Network Local Graph Blocks Budget
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def bottom (N : Nat) := max (cutoff N+1) (if N=9 then 12 else N+2)

def mergeTest (N : Nat) : Bool :=
  (List.range (N+1)).all fun a =>
    (List.range (N+1-a)).all fun b =>
      let q := 2*(bottom N:Rat)
      decide (3*(T N (a+b)-T N a-T N b) ≤ 2*q*a*b*((N:Rat)-a-b))

theorem mergeVerified :
    (List.range 9).all (fun i => mergeTest (8+i)) = true := by decide +kernel

variable {N a b m : Nat}

theorem shortMerge (hn : 8 ≤ N) (hs : N ≤ 16) (hm : bottom N ≤ m)
    (hab : a+b ≤ N) :
    let q := 2*(m:Rat)
    q*(a:Rat)*b*((N:Rat)-a-b) ≤ 3*(P N q ((a:Rat)+b)-P N q a-P N q b) := by
  have z := List.all_eq_true.mp mergeVerified (N-8) (List.mem_range.mpr (by omega))
  rw [show 8+(N-8)=N by omega] at z
  have z' := List.all_eq_true.mp z a (List.mem_range.mpr (by omega))
  have bound := of_decide_eq_true (List.all_eq_true.mp z' b (List.mem_range.mpr (by omega)))
  have f := Rat.natCast_le_natCast.mpr hm
  have v := Rat.natCast_le_natCast.mpr hab
  have diff := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (show 0 ≤ (m:Rat)-bottom N by grind) (Rat.natCast_nonneg (a:=a)))
      (Rat.natCast_nonneg (a:=b))) (show 0 ≤ (N:Rat)-a-b by grind)
  have y := congrArg (fun r : Rat => 2*(m:Rat)*r) (sum_merge N a b)
  have u := six N a (2*(m:Rat))
  have w := six N b (2*(m:Rat))
  have x := six N (a+b) (2*(m:Rat))
  rw [Rat.natCast_add] at x
  dsimp only
  grind

noncomputable def shortLaw (hn : 8 ≤ N) (hs : N ≤ 16) (hm : bottom N ≤ m) : Law where
  q := 2*(m:Rat)
  N := N
  P := P N (2*(m:Rat))
  order := Rat.natCast_nonneg
  edges := by have := Rat.natCast_nonneg (a:=m); grind
  empty := by
    have e := six N 0 (2*(m:Rat))
    simp [s6,T] at e
    grind
  merge := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩ _ _ h
    exact shortMerge hn hs hm (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add]; exact h))

variable {V : Type} {vs : List V} {A : V → V → Bool}

theorem shortParameters (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 8 ≤ N) (hs : N ≤ 16) (hm : bottom N ≤ (edges A vs).length) :
    Parameters (edges A vs) vs (shortLaw hn hs hm) := by
  refine ⟨g.nd,g.full,?_,rfl,?_⟩
  · change (vs.length:Rat)=(N:Rat)+1
    rw [len]; grind
  · rintro _ ⟨a,rfl⟩ _ _
    exact Budget.increment N a _

variable [DecidableEq V]

theorem shortReduction (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 8 ≤ N) (hs : N ≤ 16) (hm : bottom N ≤ (edges A vs).length) :
    let q := 2*((edges A vs).length:Rat)
    ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree (shortLaw hn hs hm) vs bs a ∧
      Covers bs ∧ a.size = (N:Rat) ∧ rankSum a.log = ((edges A vs).length:Rat)-N ∧
      Census.HT g + debt a.log ≤ Budget.P N q N ∧
      ∃ b ∈ bs, ∃ i, Selected g N b i := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  have par := shortParameters g len hn hs hm
  have simpG := simple_edges g
  have bounds := automatic g.con simpG
  have cyclic : (shortLaw hn hs hm).N < ((edges A vs).length:Rat) := by
    change (N:Rat) < ((edges A vs).length:Rat)
    apply Rat.natCast_lt_natCast.mpr
    unfold bottom at hm; split at hm <;> omega
  obtain ⟨bs,a,tr,cover,sz,loss,b,hb,u,atom,ded,_,big,fit,pos,cap,lo,hi,rep⟩ :=
    graph_bound hit g.con simpG bounds par cyclic
  have rankEq := (block_loss hit g.con par tr cover sz).2
  obtain ⟨k',⟨i,mem,row⟩,mx⟩ := canonical_sums g.con u
  have k := kirchhoff_cycle g.con atom big
  have d := row_cycle g.con atom big mem
  refine ⟨bs,a,tr,cover,sz,rankEq,loss,b,hb,i,atom,no_cut atom,big,fit,pos,rank_count atom pos,
    cap,lo,hi,mem,?_,k,d,fun _ hx _ hy => diameter g.con atom big hx hy,?_,?_⟩
  · intro j hj
    unfold Dsum
    rw [← row]; exact mx _ hj
  · intro M bound
    exact ⟨kirchhoff_cap g.con simpG b _ mem M bound,row_cap g.con b _ mem M (bound _ mem)⟩
  · have hd : 0 ≤ delta b := by rw [delta,Rat.max_def]; split <;> grind
    unfold value at rep
    rw [k',row,ded] at rep
    rw [width_count atom] at big fit k d rep
    exact numeric_of_bound big fit hd pos lo k d rep

#print axioms shortReduction


end Lollipop.Assembly.Short

