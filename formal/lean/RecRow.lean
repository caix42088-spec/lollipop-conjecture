/-
  Deletion identity and the contribution of all neighbour rows.
  W and R are the neighbours and non-neighbours in the undeleted graph,
  viewed inside the surviving graph. Their ordering does not matter.
-/
import RecCut
namespace Lollipop.RecSpec
open Network Assembly Local
set_option maxHeartbeats 2000000
variable {V : Type} {E : List (Edge V)} {b J : Piece E} {v : V}
  {W R xs : List V} {K D M h d : Rat}

theorem Ksum_perm (con : Connected E) (perm : b.ports.Perm (v::xs)) :
    Ksum con b = Dsum con b v + pairs (resistance con) xs := by
  unfold Ksum Dsum
  rw [pairs_perm_resistance con perm,Census.total_perm perm,cons_total,pairs,resistance_diagonal]
  grind

theorem Ksum_append (con : Connected E) (W R : List V) :
    pairs (resistance con) (W++R) =
      pairs (resistance con) W + pairs (resistance con) R +
        total W (fun i => total R (resistance con i)) := by
  induction W with
  | nil => simp [pairs,total] <;> grind
  | cons x xs ih =>
    rw [List.cons_append,pairs,pairs,ih,cons_total,sum_append']
    grind

theorem rows_id (con : Connected E) (perm : J.ports.Perm (W++R)) :
    total W (Dsum con J) =
      Ksum con J + pairs (resistance con) W - pairs (resistance con) R := by
  have k : total W (fun i => total W (resistance con i)) = 2*pairs (resistance con) W := by
    have a := double_sum W (resistance con) (resistance_diagonal con)
    have e : (fun i j => resistance con i j + resistance con j i) =
        (fun i j => 2*resistance con i j) := by
      funext i j;rw [resistance_symm con j i];grind
    rwa [e,pairs_scalar W 2 (resistance con)] at a
  have t : total W (Dsum con J) =
      total W (fun i => total W (resistance con i) + total R (resistance con i)) := by
    apply sum_congr
    intro i _
    unfold Dsum
    rw [Census.total_perm perm,sum_append']
  rw [t,total_add W (fun i => total W (resistance con i))
    (fun i => total R (resistance con i)),k,Ksum,pairs_perm_resistance con perm,Ksum_append]
  grind

theorem rowK (con : Connected E) (perm : J.ports.Perm (W++R))
    (len : (J.ports.length:Rat)=h) (sz : (W.length:Rat)=d)
    (pos : 0 < h) (bound : Limits con J K D M)
    (low : ∀ i ∈ J.ports, ∀ j ∈ J.ports, i ≠ j → 2 ≤ h*resistance con i j) :
    2*h*total W (Dsum con J) ≤
      2*h*K + h*d*(d-1)*M - 2*(h-d)*(h-d-1) := by
  have nd := List.nodup_append.mp (perm.nodup_iff.mp J.distinct)
  have l := perm.length_eq
  rw [List.length_append] at l
  have e := congrArg (fun x : Nat => (x:Rat)) l
  have r : (R.length:Rat)=h-d := by grind
  have w : pairs (resistance con) W ≤ pairs (fun _ _ => M) W :=
    pair_le_off W nd.1 (by
      intro i hi j hj _
      exact bound.diam i (perm.mem_iff.mpr (List.mem_append_left _ hi))
        j (perm.mem_iff.mpr (List.mem_append_left _ hj)))
  have rem : pairs (fun _ _ => 2) R ≤ pairs (fun i j => h*resistance con i j) R :=
    pair_le_off R nd.2.1 (by
      intro i hi j hj ne
      exact low i (perm.mem_iff.mpr (List.mem_append_right _ hi))
        j (perm.mem_iff.mpr (List.mem_append_right _ hj)) ne)
  rw [pairs_scalar R h (resistance con)] at rem
  have row := pair_constant W M
  have miss := pair_constant R 2
  rw [sz] at row
  rw [r] at miss
  have x := Rat.mul_le_mul_of_nonneg_left (show 2*pairs (resistance con) W ≤ d*(d-1)*M by grind)
    (Rat.le_of_lt pos)
  have y := Rat.mul_le_mul_of_nonneg_left bound.kir (Rat.le_of_lt pos)
  rw [rows_id con perm]
  grind

#print axioms rowK
#print axioms Ksum_perm
end Lollipop.RecSpec
