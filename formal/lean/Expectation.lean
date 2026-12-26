/-
  Rational semantics for the hitting-time system. Survival at step k
  means that the target has not been hit at any time from 0 through k.
  The first-step rule stops at the target. A walk still alive at time k
  contributes exactly k to the truncated expectation.

  The proof gives uniform rational bounds on the tail and the error.
  No topology, real-number completion or a priori integrability theorem
  is assumed.
-/
import Score
namespace Lollipop.Census.WalkLaw
open Local Graph Network
set_option maxHeartbeats 2500000
variable {V : Type} {A : V → V → Bool} {xs : List V}

theorem nonneg_total (ys : List V) (f : V → Rat) (nn : ∀ i, 0 ≤ f i) :
    0 ≤ total ys f ∧ ∀ i ∈ ys, f i ≤ total ys f := by
  induction ys with
  | nil => simp [total] <;> grind
  | cons y ys ih =>
    rw [cons_total]
    refine ⟨Rat.add_nonneg (nn y) ih.1,?_⟩
    intro i hi
    have a := nn y
    rcases List.mem_cons.mp hi with eq|mem
    · subst i; have := ih.1; grind
    · have := ih.2 i mem; grind

theorem hit_nonneg (g : Valid A xs) (t i : V) : 0 ≤ Census.time g i t := by
  have h := hitting_identity (hittingTime_equation g.con t)
    (voltage_current g.con i t) (voltage_zero g.con i t)
  change 0 ≤ hittingTime g.con i t
  rw [h]
  have nn := nonnegative g.con (voltage_current g.con i t) (voltage_zero g.con i t)
  exact (nonneg_total _ _ (fun e : Edge V => Rat.add_nonneg (nn e.1) (nn e.2))).1

noncomputable def bound (g : Valid A xs) (t : V) : Rat :=
  total xs (fun i => Census.time g i t)

theorem bound_spec (g : Valid A xs) (t : V) :
    0 ≤ bound g t ∧ ∀ i, Census.time g i t ≤ bound g t := by
  have h := nonneg_total xs _ (hit_nonneg g t)
  exact ⟨h.1,fun i => h.2 i (g.full i)⟩

theorem neighbor (g : Valid A xs) {i t : V} (ne : i ≠ t) : ∃ j, A i j = true := by
  obtain ⟨p,path,sub⟩ := g.con i t
  cases path with
  | stop => exact absurd rfl ne
  | next => exact ⟨_,edge_mem xs (sub _ List.mem_cons_self)⟩
  | back =>
    have h := edge_mem xs (sub _ List.mem_cons_self)
    exact ⟨_,(g.sym _ _).trans h⟩

def degree (A : V → V → Bool) (xs : List V) (i : V) :=
  total xs (fun j => if A i j then (1 : Rat) else 0)

def numerator (A : V → V → Bool) (xs : List V) (i : V) (f : V → Rat) :=
  total xs (fun j => if A i j then f j else 0)

def mean (A : V → V → Bool) (xs : List V) (i : V) (f : V → Rat) :=
  numerator A xs i f / degree A xs i

theorem degree_pos (g : Valid A xs) {i t : V} (ne : i ≠ t) : 0 < degree A xs i := by
  obtain ⟨j,h⟩ := neighbor g ne
  have le := (nonneg_total xs (fun k => if A i k then (1 : Rat) else 0)
    (by intro k; split <;> grind)).2 j (g.full j)
  rw [ite_eq_left h] at le
  unfold degree
  grind

theorem numerator_const (A : V → V → Bool) (xs : List V) (i : V) (c : Rat) :
    numerator A xs i (fun _ => c) = c * degree A xs i := by
  unfold numerator degree
  rw [← total_scalar]
  apply congrArg (total xs)
  funext j
  split <;> grind

theorem numerator_linear (A : V → V → Bool) (xs : List V) (i : V) :
    IsLinearForm (numerator A xs i) := by
  intro f a h
  unfold numerator
  rw [← total_scalar, ← total_add]
  apply congrArg (total xs)
  funext j
  unfold plusScaled
  split <;> grind

theorem mean_mul {i : V} (pos : 0 < degree A xs i) (f : V → Rat) :
    mean A xs i f * degree A xs i = numerator A xs i f :=
  Rat.div_mul_cancel (by grind)

theorem mean_mono {i : V} (pos : 0 < degree A xs i) {f h : V → Rat}
    (le : ∀ j, f j ≤ h j) : mean A xs i f ≤ mean A xs i h := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [mean_mul pos, mean_mul pos]
  apply total_mono
  intro j
  split
  · exact le j
  · grind

theorem mean_const {i : V} (pos : 0 < degree A xs i) (c : Rat) :
    mean A xs i (fun _ => c) = c := by
  unfold mean
  rw [numerator_const, Rat.mul_div_cancel (by grind)]

theorem mean_linear (A : V → V → Bool) (xs : List V) (i : V) :
    IsLinearForm (mean A xs i) := by
  intro f a h
  unfold mean
  rw [numerator_linear A xs i f a h, Rat.div_def, Rat.div_def, Rat.div_def]
  grind

theorem hit_step (g : Valid A xs) {i t : V} (ne : i ≠ t) :
    Census.time g i t = 1 + mean A xs i (fun j => Census.time g j t) := by
  let f := fun j => Census.time g j t
  have h := (time_step g t).2 i ne
  change numerator A xs i (fun _ => f i) = numerator A xs i (fun j => f j + 1) at h
  have id : (fun j => f j + 1) = plusScaled f 1 (fun _ => 1) := by
    funext j; unfold plusScaled; grind
  rw [numerator_const,id,numerator_linear A xs i f 1 _,numerator_const] at h
  change f i = 1 + mean A xs i f
  have d := degree_pos g ne
  have e := mean_mul d f
  have hz : (f i - (1 + mean A xs i f)) * degree A xs i = 0 := by grind
  have := (Rat.mul_eq_zero.mp hz).resolve_right (by grind)
  grind

variable [DecidableEq V]

/-- An alive walk incurs one unit of cost before choosing its neighbor.
    Stopping after k steps assigns k to every path whose hit is later. -/
def truncated (A : V → V → Bool) (xs : List V) (t : V) : Nat → V → Rat
  | 0, _ => 0
  | k+1, i => if i = t then 0 else 1 + mean A xs i (truncated A xs t k)

/-- Probability of avoiding t through time k, starting from i. -/
def survival (A : V → V → Bool) (xs : List V) (t : V) : Nat → V → Rat
  | 0, i => if i = t then 0 else 1
  | k+1, i => if i = t then 0 else mean A xs i (survival A xs t k)

theorem survival_nn (g : Valid A xs) (t : V) (k : Nat) :
    ∀ i, 0 ≤ survival A xs t k i := by
  induction k with
  | zero => intro i; rw [survival]; split <;> grind
  | succ k ih =>
    intro i
    rw [survival]
    split
    · grind
    next ne =>
      have d := degree_pos g ne
      exact (mean_const d 0) ▸ (mean_mono d (f := fun _ => 0) ih)

theorem survival_step (g : Valid A xs) (t : V) (k : Nat) :
    ∀ i, survival A xs t (k+1) i ≤ survival A xs t k i := by
  induction k with
  | zero =>
    intro i
    rw [survival,survival]
    split
    · grind
    next ne =>
      have d := degree_pos g ne
      have q := mean_mono d (f := survival A xs t 0) (h := fun _ => 1)
        (by intro j; rw [survival]; split <;> grind)
      rwa [mean_const d] at q
  | succ k ih =>
    intro i
    have id : survival A xs t (k+1) i =
        if i = t then 0 else mean A xs i (survival A xs t k) := rfl
    rw [survival,id]
    split
    · grind
    next ne => exact mean_mono (degree_pos g ne) ih

theorem survival_le_one (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    survival A xs t k i ≤ 1 := by
  induction k with
  | zero => rw [survival]; split <;> grind
  | succ k ih => exact Rat.le_trans (survival_step g t k i) ih

theorem increment (g : Valid A xs) (t : V) (k : Nat) :
    ∀ i, truncated A xs t (k+1) i = truncated A xs t k i + survival A xs t k i := by
  induction k with
  | zero =>
    intro i
    rw [truncated,truncated,survival]
    split
    · grind
    next ne =>
      have id : truncated A xs t 0 = (fun _ => 0) := by funext j; rfl
      rw [id,mean_const (degree_pos g ne)]
      grind
  | succ k ih =>
    intro i
    have id : truncated A xs t (k+1) =
        plusScaled (truncated A xs t k) 1 (survival A xs t k) := by
      funext j
      rw [ih]
      unfold plusScaled
      grind
    rw [truncated, survival]
    have step : truncated A xs t (k+1) i =
        if i = t then 0 else 1 + mean A xs i (truncated A xs t k) := rfl
    rw [step,id,mean_linear A xs i _ 1 _]
    split <;> grind

theorem tail_sum (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    truncated A xs t k i =
      total (List.range k) (fun r => survival A xs t r i) := by
  have add (ys : List Nat) (k : Nat) (f : Nat → Rat) :
      total (ys ++ [k]) f = total ys f + f k := by
    induction ys with
    | nil => simp [total] <;> grind
    | cons y ys ih => rw [List.cons_append,cons_total,cons_total,ih]; grind
  induction k with
  | zero => rfl
  | succ k ih => rw [increment g t k i,ih,List.range_succ,add]

theorem truncated_mono (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    truncated A xs t k i ≤ truncated A xs t (k+1) i := by
  rw [increment g]
  have := survival_nn g t k i
  grind

theorem tail_lower (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    (k : Rat) * survival A xs t k i ≤ truncated A xs t k i := by
  induction k with
  | zero => rw [truncated]; grind
  | succ k ih =>
    rw [increment g t k i]
    have a := survival_step g t k i
    have b := Rat.mul_le_mul_of_nonneg_left a
      (show (0:Rat) ≤ (k:Rat) from Rat.natCast_nonneg)
    grind

theorem truncation_error (g : Valid A xs) (t : V) (k : Nat) : ∀ i,
    truncated A xs t k i ≤ Census.time g i t ∧
    Census.time g i t ≤ truncated A xs t k i + bound g t * survival A xs t k i := by
  have hz : Census.time g t t = 0 := (time_step g t).1
  induction k with
  | zero =>
    intro i
    rw [truncated,survival]
    refine ⟨hit_nonneg g t i, ?_⟩
    split
    next e => subst i; rw [hz]; grind
    · have := (bound_spec g t).2 i; grind
  | succ k ih =>
    intro i
    rw [truncated,survival]
    split
    next e => subst i; rw [hz]; grind
    next ne =>
      rw [hit_step g ne]
      have d := degree_pos g ne
      let f := fun j => Census.time g j t
      let z := truncated A xs t k
      let s := survival A xs t k
      have a := mean_mono d (f := z) (h := f) (fun j => (ih j).1)
      have b := mean_mono d (f := f) (h := plusScaled z (bound g t) s)
        (fun j => (ih j).2)
      rw [mean_linear A xs i z _ s] at b
      change 1 + mean A xs i z ≤ 1 + mean A xs i f ∧
        1 + mean A xs i f ≤ 1 + mean A xs i z + bound g t * mean A xs i s
      grind

/-- Uniform bounds, valid even for k = 0 or for a single-vertex graph. -/
theorem rates (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    (k : Rat) * survival A xs t k i ≤ bound g t ∧
    (k : Rat) * (Census.time g i t - truncated A xs t k i) ≤ bound g t ^ 2 := by
  obtain ⟨a,b⟩ := truncation_error g t k i
  have c := tail_lower g t k i
  obtain ⟨nn,upper⟩ := bound_spec g t
  have le := Rat.le_trans c (Rat.le_trans a (upper i))
  refine ⟨le,?_⟩
  have e := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ (k:Rat) from Rat.natCast_nonneg)
  have d := Rat.mul_le_mul_of_nonneg_left le nn
  grind

theorem eventually_small {C ε : Rat} (he : 0 < ε) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ x : Rat, (k:Rat)*x ≤ C → x < ε := by
  refine ⟨((C / ε).floor + 1).toNat, ?_⟩
  intro k hk x hx
  have h1 := Rat.lt_floor_add_one (C / ε)
  have h2 := Rat.intCast_le_intCast.mpr
    (show (C / ε).floor + 1 ≤ (k:Int) by omega)
  rw [Rat.intCast_natCast] at h2
  have h3 := (Rat.div_lt_iff he).mp (show C / ε < (k:Rat) by grind)
  exact Rat.lt_of_mul_lt_mul_left (by grind : (k:Rat)*x < (k:Rat)*ε) Rat.natCast_nonneg

/-- Every positive rational error threshold is reached uniformly over
    starting vertices. Thus the limiting first-hit expectation is H. -/
theorem expectation (g : Valid A xs) (t : V) :
    ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ i,
      -ε < truncated A xs t k i - Census.time g i t ∧
      truncated A xs t k i - Census.time g i t < ε := by
  intro ε he
  obtain ⟨K,h⟩ := eventually_small (C := bound g t ^ 2) he
  refine ⟨K,?_⟩
  intro k hk i
  have a := h k hk _ (rates g t k i).2
  have b := (truncation_error g t k i).1
  grind

/-- The probability of no hit by time k tends to zero uniformly. -/
theorem eventual_hit (g : Valid A xs) (t : V) :
    ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ i,
      0 ≤ survival A xs t k i ∧ survival A xs t k i < ε := by
  intro ε he
  obtain ⟨K,h⟩ := eventually_small (C := bound g t) he
  exact ⟨K, fun k hk i => ⟨survival_nn g t k i,h k hk _ (rates g t k i).1⟩⟩

#print axioms tail_sum
#print axioms rates
#print axioms expectation
#print axioms eventual_hit
end Lollipop.Census.WalkLaw

