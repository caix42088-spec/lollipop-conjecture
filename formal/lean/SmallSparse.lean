import SingleCore

namespace Lollipop.Assembly.Short
open Network Local Graph Graph.PathHit.Correction Rank.SmallOrder
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

def cutoff (N : Nat) : Nat :=
  match N with
  | 8 => 7
  | 9 => 9
  | 10 => 10
  | 11 => 12
  | 12 => 14
  | 13 => 16
  | 14 => 18
  | 15 => 20
  | 16 => 22
  | _ => (3*N-1)/2

def target (N : Nat) := Dvalue (N+1) (outside (N+1) (K (N+1)))

theorem target_eq (N : Nat) (hn : 5 ≤ N) : Rank.Near.threshold (N+1) = (target N).value :=
  actual_eq (legal (actual_ranking (N+1) (by omega)).2.2.1)

def wc (N : Nat) : Bool :=
  let n := N+1
  decide ((6*(cutoff N:Rat)-n-1)*((n:Rat)^3-n) < 18*(target N).value)

theorem wc_all : (List.range 17).all (fun i => wc (8+i)) = true := by decide +kernel

variable {V : Type} {A : V → V → Bool} {vs : List V} {N m : Nat}

theorem wiener_cut (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 8 ≤ N) (small : N ≤ 24)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    cutoff N < (edges A vs).length := by
  have e := List.all_eq_true.mp wc_all (N-8) (List.mem_range.mpr (by omega))
  rw [show 8+(N-8)=N by omega] at e
  have z := of_decide_eq_true e
  rw [target_eq N (by omega)] at high
  have h := ht_wiener g (by omega)
  rw [len] at h
  apply Classical.byContradiction
  intro bad
  have b := Rat.natCast_le_natCast.mpr (Nat.le_of_not_gt bad)
  have p := Rat.natCast_nonneg (a:=N)
  have t := Rat.mul_nonneg (show 0 ≤ (cutoff N:Rat)-(edges A vs).length by grind)
    (Rat.mul_nonneg (show 0 ≤ ((N+1:Nat):Rat) by grind)
      (Rat.mul_nonneg (show 0 ≤ ((N+1:Nat):Rat)-1 by grind)
        (show 0 ≤ ((N+1:Nat):Rat)+1 by grind)))
  grind

theorem dense_eighteen (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 17 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    3*(N:Rat) ≤ 2*((edges A vs).length:Rat) := by
  by_cases lg : 25 ≤ N
  · exact dense_contender g len lg high
  have h := wiener_cut g len (by omega) (by omega) high
  have eq : cutoff N = (3*N-1)/2 := by unfold cutoff; split <;> omega
  rw [eq] at h
  have f := Rat.natCast_le_natCast.mpr (show 3*N ≤ 2*(edges A vs).length by omega)
  grind

#print axioms wiener_cut
#print axioms dense_eighteen


end Lollipop.Assembly.Short

