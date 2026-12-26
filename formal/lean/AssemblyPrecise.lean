/-
  Simultaneous representative bounds at the original and the improved
  per-block costs. The optimizing row for resistance need not be the
  optimizing row for the symmetric hitting time.
-/
import AssemblyReprice
import AssemblyReduction
namespace Lollipop.Assembly
open Network Local Graph Blocks Reprice
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V} {b : Piece (edges A vs)}
  {i : V} {N : Nat} {g : Census.Valid A vs}

theorem actual_basic (g : Census.Valid A vs) (atom : Atom b)
    (u : Estimate b) (ded : u.δ = delta b) (D : Law) (fit : width b ≤ D.N) :
    actual (Census.time g) D b ≤
      base (2*((edges A vs).length:Rat)) (width b) (D.N-width b) u.K u.D (delta b) := by
  obtain ⟨i,hi,e⟩ := (row_info (Census.time g) atom).1
  have p := pair_bound (Census.time g) u (hittingTime_equation g.con)
  have r := row_bound (Census.time g) u (hittingTime_equation g.con) i hi
  have w : (b.ports.length:Rat) = width b+1 := by unfold width; grind
  rw [w,ded] at p r
  have := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ D.N-width b by grind)
  unfold actual base
  rw [e]
  grind

theorem actual_improved (g : Census.Valid A vs) (atom : Atom b) (large : 2 ≤ width b)
    (u : Estimate b) (ded : u.δ = delta b) (L : Law) (fit : width b ≤ L.N)
    (edges_le : width b+1 ≤ ((edges A vs).length:Rat))
    (positive : 0 < missing b) {K D : Rat} (leK : u.K ≤ K) (leD : u.D ≤ D)
    (capK : 4*(K-width b) ≤ missing b*(width b+1)) (capD : 4*D ≤ width b*(width b+1)) :
    actual (Census.time g) L b ≤
      refined (width b) (L.N-width b) (edges A vs).length (missing b) (delta b) K D := by
  obtain ⟨i,hi,e⟩ := (row_info (Census.time g) atom).1
  have p := improved_pairs g atom large u ded positive leK edges_le capK
  have r := improved_row g atom large u ded hi leD edges_le capD
  have := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ L.N-width b by grind)
  have cnt : choose (width b+1)-missing b = edgeCount b := by unfold missing rank choose; grind
  unfold actual refined
  rw [e,cnt]
  grind

private theorem widen {ell H L P p cost bound : Rat}
    (h : ell*H ≤ ell*P-L*(p-cost)) (l : 0 ≤ L) (le : cost ≤ bound) :
    ell*H ≤ ell*P-L*(p-bound) := by
  have := Rat.mul_le_mul_of_nonneg_left le l
  grind

structure Precise (g : Census.Valid A vs) (N : Nat) (b : Piece (edges A vs)) (i : V) : Prop where
  selected : Selected g N b i
  improved : ∀ K D : Rat, 0 < missing b → Ksum g.con b ≤ K → Dsum g.con b i ≤ D →
    4*(K-width b) ≤ missing b*(width b+1) → 4*D ≤ width b*(width b+1) →
    let q := 2*((edges A vs).length:Rat)
    rank b*Census.HT g ≤ rank b*Budget.P N q N -
      (((edges A vs).length:Rat)-N)*(Budget.P N q (width b) -
        refined (width b) ((N:Rat)-width b) (edges A vs).length (missing b) (delta b) K D)

theorem precise_reduction {N : Nat} (g : Census.Valid A vs) (len : vs.length = N+1)
    (hn : 10 ≤ N) (dense : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat)) :
    let q := 2*((edges A vs).length:Rat)
    let D := Budget.law N q hn dense
    ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree D vs bs a ∧
      Covers bs ∧ a.size = (N:Rat) ∧ rankSum a.log = ((edges A vs).length:Rat)-N ∧
      Census.HT g + total bs (Reprice.gap (Census.time g) D) ≤ Budget.P N q N ∧
      Census.HT g + debt a.log ≤ Budget.P N q N ∧
      ∃ b ∈ bs, ∃ i, Precise g N b i := by
  let q := 2*((edges A vs).length:Rat)
  let D := Budget.law N q hn dense
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  have par := Budget.parameters g.nd g.full len hn dense
  have simpG := simple_edges g
  have n : 10 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr hn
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
      have rep := widen bound l (actual_basic g atom u ded D fit)
      rw [ke,row,width_count atom] at rep
      rw [width_count atom] at big fit k d
      exact numeric_of_bound big fit hd pos lo k d rep
  · intro K D' p lk ld ck cd
    have edges_le : width b+1 ≤ ((edges A vs).length:Rat) := by grind
    exact widen bound l (actual_improved g atom big u ded D fit edges_le p
      (by rw [ke]; exact lk) (by rw [row]; exact ld) ck cd)

#print axioms Lollipop.Assembly.precise_reduction
end Lollipop.Assembly
