/-
  Verification of the closed hitting-time formula on the exact Boolean
  models. This includes short cliques, an empty tail, both directions,
  and both choices of deleted-edge flag.
-/
import PathHit

namespace Lollipop.Graph.PathHit
open Local
set_option maxHeartbeats 3000000

/-- Definitionally the same relation as model, without Fin wrappers. -/
def adjacent (p : Nat) (del : Bool) (i j : Nat) : Bool :=
  decide ((i < j ∧ ((j < p ∧ ¬ (del = true ∧ i = 0 ∧ j + 1 = p)) ∨
      (p ≤ j ∧ i + 1 = j))) ∨
    (j < i ∧ ((i < p ∧ ¬ (del = true ∧ j = 0 ∧ i + 1 = p)) ∨
      (p ≤ i ∧ j + 1 = i))))

def edgeCost (n p : Nat) (del : Bool) (i k j : Nat) : Rat :=
  (p : Rat) * (time n p del i k - time n p del j k - 1)

def row (n p : Nat) (del : Bool) (i k : Nat) : Rat :=
  accum n (fun j => if adjacent p del i j then edgeCost n p del i k j else 0)

theorem adjacent_chain {p i j : Nat} (del : Bool) (hi : p ≤ i) :
    adjacent p del i j = true ↔ j+1 = i ∨ i+1 = j := by
  unfold adjacent
  rw [decide_eq_true_iff]
  cases del <;> simp <;> omega

theorem adjacent_core {p i j : Nat} (del : Bool) (hp : 2 ≤ p) (hi : i < p) :
    adjacent p del i j = true ↔
      (j < p ∧ i ≠ j ∧ ¬ (del = true ∧
        ((i = 0 ∧ j = root p) ∨ (i = root p ∧ j = 0)))) ∨
      (i = root p ∧ j = p) := by
  unfold adjacent root
  rw [decide_eq_true_iff]
  cases del <;> simp <;> omega

/-- The terminal ghost value (at n) contributes zero, so the tail
    recurrence includes the final vertex without adding a graph edge. -/
theorem tail_law {n p i k : Nat} (del : Bool) (hp : 2 ≤ p)
    (hi : p ≤ i) (hin : i < n) (hk : k < n) (ne : i ≠ k) :
    row n p del i k = 0 := by
  let f := edgeCost n p del i k
  have eq : (fun j => if adjacent p del i j then f j else 0) =
      (fun j => spike (i-1) (f (i-1)) j + spike (i+1) (f (i+1)) j) := by
    funext j
    simp only [adjacent_chain del hi]
    unfold spike
    split <;> split <;> split <;> grind
  change accum n (fun j => if adjacent p del i j then f j else 0) = 0
  rw [eq, accum_add n (spike (i-1) (f (i-1))) (spike (i+1) (f (i+1))),
    accum_spike, accum_spike, ite_eq_left (show i-1 < n by omega)]
  have hprev : root p ≤ i-1 := by unfold root; omega
  have hnow : root p ≤ i := by unfold root; omega
  have a := time_diff (n := n) (j := k) del hp hprev
  have b := time_diff (n := n) (j := k) del hp hnow
  have c := height_succ hprev
  rw [show i-1+1=i by omega] at a c
  unfold f edgeCost
  by_cases nxt : i+1 < n
  · rw [ite_eq_left nxt]
    by_cases lk : i < k
    · rw [ite_eq_left (show i-1 < k by omega)] at a
      rw [ite_eq_left lk] at b
      grind
    · rw [ite_eq_right (show ¬ i-1 < k by omega)] at a
      rw [ite_eq_right lk] at b
      grind
  · rw [ite_eq_right nxt]
    rw [ite_eq_right (show ¬ i-1 < k by omega)] at a
    have h : height p i = tail n p := by
      unfold height tail
      rw [base_chain hnow]
      have ci : (i : Rat)+1 = (n : Rat) := by
        have e := congrArg (fun l : Nat => (l : Rat)) (show i+1=n by omega)
        grind
      have cr := congrArg (fun l : Nat => (l : Rat)) (root_next hp)
      grind
    grind

theorem core_expansion {p i : Nat} (del : Bool) (hp : 2 ≤ p) (hi : i < p)
    (f : Nat → Rat) :
    (fun j => if adjacent p del i j then f j else 0) =
    (fun j => ((if j < p ∧ i ≠ j then f j else 0) -
      spike (root p) (if del = true ∧ i = 0 then f (root p) else 0) j -
      spike 0 (if del = true ∧ i = root p then f 0 else 0) j) +
      spike p (if i = root p then f p else 0) j) := by
  funext j
  have hr := root_lt hp
  have hz := root_pos hp
  simp only [adjacent_core del hp hi,spike]
  grind

theorem core_row {n p i k : Nat} (del : Bool) (hp : 2 ≤ p) (hn : p ≤ n) (hi : i < p) :
    row n p del i k =
    (p : Rat) * potential n p del (base p k) i -
      (if del = true ∧ i = 0 then edgeCost n p del i k (root p) else 0) -
      (if del = true ∧ i = root p then edgeCost n p del i k 0 else 0) +
      (if p < n then (if i = root p then edgeCost n p del i k p else 0) else 0) := by
  let f := edgeCost n p del i k
  let g := fun j => if j < p ∧ i ≠ j then f j else 0
  let a := spike (root p) (if del = true ∧ i = 0 then f (root p) else 0)
  let b := spike 0 (if del = true ∧ i = root p then f 0 else 0)
  let c := spike p (if i = root p then f p else 0)
  unfold row
  rw [core_expansion del hp hi]
  change accum n (fun j => g j - a j - b j + c j) = _
  rw [accum_add n (fun j => g j - a j - b j) c, accum_sub n (fun j => g j - a j) b,
    accum_sub n g a]
  have eg : accum n g = (p : Rat) * potential n p del (base p k) i :=
    complete_row del hp hn hi
  rw [eg]
  unfold a b c f
  have hr := root_lt hp
  rw [accum_spike, accum_spike, accum_spike,
    ite_eq_left (show root p < n by omega), ite_eq_left (show 0 < n by omega)]

theorem missing_root {n p k : Nat} (hd : 4 ≤ p) :
    edgeCost n p true (root p) k 0 = (p : Rat) * (gap n p true (base p k) - 1) := by
  have hp : 2 ≤ p := by omega
  unfold edgeCost
  rw [core_diff true hp (root_lt hp) (by omega), potential_gap hd]
  grind

theorem missing_zero {n p k : Nat} (hd : 4 ≤ p) :
    edgeCost n p true 0 k (root p) = (p : Rat) * (-gap n p true (base p k) - 1) := by
  have hp : 2 ≤ p := by omega
  unfold edgeCost
  rw [core_diff true hp (by omega) (root_lt hp)]
  have := potential_gap (n := n) (k := base p k) hd
  grind

theorem root_bridge {n p k : Nat} (del : Bool) (hp : 2 ≤ p)
    (hn : p ≤ n) (hk : k < n) (ne : root p ≠ k) :
    (if p < n then edgeCost n p del (root p) k p else 0) =
      (p : Rat) * (spike (base p k) (mass n p del) (root p) - 2 * tail n p) := by
  have a := time_diff (n := n) (j := k) del hp (Nat.le_refl (root p))
  rw [root_next hp,height_core (root_lt hp)] at a
  unfold edgeCost spike
  by_cases gt : root p < k
  · have hn' : p < n := by unfold root at gt; omega
    rw [ite_eq_left hn', base_chain (show root p ≤ k by omega),ite_eq_left rfl]
    rw [ite_eq_left gt] at a
    unfold mass
    grind
  · have h : k < p := by unfold root at *; omega
    rw [base_core h,ite_eq_right ne]
    rw [ite_eq_right gt] at a
    split
    · grind
    next nle =>
      have e : n = p := by omega
      subst n
      unfold tail
      grind

theorem core_law {n p i k : Nat} {del : Bool} (hp : 2 ≤ p)
    (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hi : i < p) (hk : k < n) (ne : i ≠ k) : row n p del i k = 0 := by
  rw [core_row del hp hn hi]
  have nz : root p ≠ 0 := by unfold root; omega
  by_cases ir : i = root p
  · subst i
    simp only [nz, and_false, and_true, ↓reduceIte]
    rw [root_bridge del hp hn hk ne]
    unfold potential
    rw [show spike (root p) (rootBias n p del (base p k)) (root p) =
      rootBias n p del (base p k) by simp [spike],
      show spike 0 (zeroBias n p del (base p k)) (root p) = 0 by simp [spike,nz]]
    unfold rootBias
    cases del
    · simp only [Bool.false_eq_true,↓reduceIte,defect,gap] <;> grind
    · rw [ite_eq_left rfl,missing_root (hd rfl)]
      simp only [defect,↓reduceIte]
      grind
  · have ib : i ≠ base p k := by unfold base; omega
    simp only [ir, and_false, ↓reduceIte, ite_self]
    unfold potential
    rw [show spike (root p) (rootBias n p del (base p k)) i = 0 by simp [spike,ir],
      show spike (base p k) (mass n p del) i = 0 by simp [spike,ib]]
    by_cases iz : i = 0
    · subst i
      simp only [spike,and_true,↓reduceIte,zeroBias]
      cases del
      · simp only [Bool.false_eq_true,↓reduceIte,defect,gap] <;> grind
      · rw [ite_eq_left rfl,missing_zero (hd rfl)]
        simp only [defect,↓reduceIte]
        grind
    · simp only [spike,iz,and_false,↓reduceIte] <;> grind

theorem row_zero {n p i k : Nat} {del : Bool} (hp : 2 ≤ p)
    (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hi : i < n) (hk : k < n) (ne : i ≠ k) : row n p del i k = 0 := by
  by_cases small : i < p
  · exact core_law hp hn hd small hk ne
  · exact tail_law del hp (by omega) hi hk ne

def times (n p : Nat) (del : Bool) (i j : Fin n) := time n p del i.val j.val

theorem step_formula {n p : Nat} {del : Bool}
    (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p) (k : Fin n) :
    Step (model n p del) (List.finRange n) k (fun i => times n p del i k) := by
  refine ⟨time_diag _ _ _ _,?_⟩
  intro i ne
  let lhs := fun j : Fin n => if model n p del i j then times n p del i k else 0
  let rhs := fun j : Fin n => if model n p del i j then times n p del j k + 1 else 0
  have h := row_zero hp hn hd i.isLt k.isLt (Fin.val_ne_of_ne ne)
  have eq : row n p del i.val k.val = (p : Rat) *
      (total (List.finRange n) lhs - total (List.finRange n) rhs) := by
    rw [← total_sub, ← total_scalar]
    have point : (fun j : Fin n => if adjacent p del i.val j.val then
        edgeCost n p del i.val k.val j.val else 0) =
        (fun j => (p : Rat) * (lhs j - rhs j)) := by
      funext j
      unfold lhs rhs times edgeCost
      change (if model n p del i j then _ else _) = _
      split <;> grind
    exact congrArg (total (List.finRange n)) point
  rw [eq] at h
  have hz := (Rat.mul_eq_zero.mp h).resolve_left (p_ne hp)
  change total (List.finRange n) lhs = total (List.finRange n) rhs
  grind

theorem hitting_formula {n p : Nat} {del : Bool}
    (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p) (i k : Fin n) :
    Network.hittingTime (model_connected (n := n) hd) i k = time n p del i.val k.val := by
  have h := (step_iff (model_sym n p del) (model_diag n p del)
    (List.nodup_finRange n) List.mem_finRange).mp (step_formula hp hn hd k)
  have eq := Network.hitting_unique (model_connected (n := n) hd)
    (Network.hittingTime_equation (model_connected (n := n) hd) k) h
  exact congrFun eq i

#print axioms row_zero
#print axioms step_formula
#print axioms hitting_formula
end Lollipop.Graph.PathHit

