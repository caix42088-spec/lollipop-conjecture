import RankLarge
import ExtraCharge
import AssemblyTail
import Global
import PathSparse

namespace Lollipop.Assembly
open Network Local Graph Blocks Graph.PathHit.Correction Rank.SmallOrder
set_option maxHeartbeats 2400000
variable {V : Type} {vs : List V} {A : V → V → Bool} {N : Nat}

theorem above_target {n : Nat} (hn : 145 ≤ n) {x : Rat}
    (high : Rank.Near.threshold n ≤ x) : Exterior.F (n:Rat) ≤ 6250*x := by
  have z := outside_target n hn
  change Exterior.F (n:Rat) < 6250*Rank.Near.threshold n at z
  grind

theorem dense_contender (g : Census.Valid A vs) (len : vs.length = N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    3*(N:Rat) ≤ 2*((edges A vs).length:Rat) := by
  apply Classical.byContradiction
  intro bad
  have nn := Rat.natCast_nonneg (a:=N)
  have mu := Rat.mul_le_mul_of_nonneg_right (show 2*((edges A vs).length:Rat) ≤ 3*(N:Rat) by grind) nn
  have le : 2*((edges A vs).length:Rat)*((vs.length:Rat)-1) ≤ 3*(vs.length:Rat)^2 := by
    rw [len]; grind
  by_cases big : 145 ≤ N+1
  · have target := above_target big high
    have h := ht_low_edges g le
    rw [len] at h
    have n : 145 ≤ ((N+1:Nat):Rat) := Rat.natCast_le_natCast.mpr big
    have pp := Rat.mul_pos (Rat.pow_pos (n:=3) (show 0 < ((N+1:Nat):Rat) by grind))
      (show 0 < 268*((N+1:Nat):Rat)^2-6000*((N+1:Nat):Rat)-6250 by
        have := Rat.mul_nonneg (show 0 ≤ ((N+1:Nat):Rat)-145 by grind) (show 0 ≤ ((N+1:Nat):Rat) by grind)
        grind)
    unfold Exterior.F at target
    grind
  · have t : 2*(edges A vs).length*N ≤ 3*(N+1)^2 := Rat.natCast_le_natCast.mp (by rw [len] at le; grind)
    have b := (PathHit.sparse_witnesses (n:=N+1) (by omega) g len (by simpa using t)).2
    have v : admitted (N+1) (.D ((N+1)/2)) := by
      simp [admitted,show N+1<145 by omega,Rank.SmallOrder.valid]; omega
    have f : actual (N+1) (.D ((N+1)/2)) ≤ Rank.Near.threshold (N+1) := by
      unfold Rank.Near.threshold
      by_cases e : (N+1)/2=outside (N+1) (K (N+1))
      · rw [e]; exact Rat.le_refl
      exact Rat.le_of_lt ((actual_ranking (N+1) (by omega)).2.2.2.2.2 _ v e)
    rw [actual,dite_eq_left (by omega : 4 ≤ (N+1)/2)] at f
    grind

variable [DecidableEq V] {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V}

/-- Once the representative has 145 vertices, every cycle in the graph
    is accounted for by the representative's cycle rank. -/
theorem no_surplus (g : Census.Valid A vs) (len : vs.length = N+1)
    (hn : 10 ≤ N) (dense : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat))
    {bs : List (Piece (edges A vs))} {a : Blocks.Entry}
    (tr : Tree (Budget.law N _ hn dense) vs bs a)
    (cov : Covers bs) (full : a.size=(N:Rat)) (mem : b ∈ bs)
    (s : Selected g N b i) (big : 144 ≤ width b)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ((edges A vs).length:Rat)-N-rank b=0 := by
  obtain ⟨lo,hi,cases,merged,gap⟩ := s.large_control big high
  have near := s.near_data big lo hi
  have lg : 240 ≤ (N:Rat) := by grind
  have tot := s.total
  have cap : width b*(width b-1)-2 ≤ 2*(((edges A vs).length:Rat)-N) := by
    unfold missing choose at cases
    grind
  have cyc := Rank.Near.cycle_lower lg (Rat.le_of_lt lo) cap
  have le : ((edges A vs).length:Rat)-N-rank b ≤ 24 := by grind
  have nn : 0 ≤ ((edges A vs).length:Rat)-N-rank b := by grind
  by_cases z : ((edges A vs).length:Rat)-N-rank b=0
  · exact z
  have par := Budget.parameters g.nd g.full len hn dense
  have tax := total_penalty g tr cov mem par full rfl (fun j => P_exact N j _) s lg cyc le (by grind)
  have gain := Rank.Near.exterior_gain near.near (N:=(N:Rat)) (by grind) (by grind) merged nn
  have fail := Rank.Near.exterior_exclusion (H:=Census.HT g) lg nn gain (by grind) gap
  grind

def Core (g : Census.Valid A vs) (N : Nat) (b : Piece (edges A vs)) (i : V) : Prop :=
  Selected g N b i ∧ 144 ≤ width b ∧ 13*(N:Rat)<25*width b ∧ 5*width b<3*(N:Rat) ∧
  (missing b=0 ∨ missing b=1) ∧ ((edges A vs).length:Rat)-N-rank b=0

theorem core_or_small (g : Census.Valid A vs) (len : vs.length = N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ bs : List (Piece (edges A vs)), Covers bs ∧ ∃ b ∈ bs, ∃ i,
    Core g N b i ∨ (N<429 ∧ width b<144 ∧ Selected g N b i) := by
  have dense := dense_contender g len hn high
  obtain ⟨bs,a,tr,cov,full,_,_,b,mem,i,s⟩ := full_reduction g len (by omega) dense
  refine ⟨bs,cov,b,mem,i,?_⟩
  by_cases big : 144 ≤ width b
  · obtain ⟨lo,hi,miss,_⟩ := s.large_control big high
    exact .inl ⟨s,big,lo,hi,by grind,no_surplus g len _ dense tr cov full mem s big high⟩
  refine .inr ⟨?_,by grind,s⟩
  by_cases lg : 429 ≤ N
  · have t := above_target (by omega : 145 ≤ N+1) high
    rw [Rat.natCast_add] at t
    exact False.elim (big (s.wide lg (by grind)))
  omega

theorem single_core (g : Census.Valid A vs) (len : vs.length = N+1) (hn : 429 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    ∃ bs : List (Piece (edges A vs)), Covers bs ∧ ∃ b ∈ bs, ∃ i, Core g N b i := by
  obtain ⟨bs,cov,b,mem,i,h⟩ := core_or_small g len (by omega) high
  exact ⟨bs,cov,b,mem,i,h.resolve_right (by intro x; have := x.1;omega)⟩

#print axioms dense_contender
#print axioms no_surplus
#print axioms single_core
end Lollipop.Assembly
