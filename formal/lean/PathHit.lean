/-
  A closed formula for all directed hitting times on L_p and D_p.
  Coordinates are natural numbers, so the finite sums are independent
  of transports between different types Fin n. The application to Step
  and uniqueness is in PathHitStep.lean.
-/
import Models

namespace Lollipop.Graph.PathHit
open Local
set_option maxHeartbeats 2400000


theorem total_sub {V : Type} (xs : List V) (f g : V → Rat) :
    total xs (fun i => f i - g i) = total xs f - total xs g :=
  Network.Foster.sub xs f g

theorem total_zero {V : Type} (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons_total,ih,Rat.zero_add]

/-- Sum of a single nonzero entry. An out-of-range index contributes zero. -/
def spike (k : Nat) (c : Rat) (i : Nat) := if i = k then c else 0

def accum (n : Nat) (f : Nat → Rat) : Rat :=
  total (List.finRange n) (fun i => f i.val)

theorem accum_add (n : Nat) (f g : Nat → Rat) :
    accum n (fun i => f i + g i) = accum n f + accum n g :=
  total_add (List.finRange n) (fun i => f i.val) (fun i => g i.val)

theorem accum_sub (n : Nat) (f g : Nat → Rat) :
    accum n (fun i => f i - g i) = accum n f - accum n g :=
  total_sub (List.finRange n) (fun i => f i.val) (fun i => g i.val)

theorem accum_scalar (n : Nat) (k : Rat) (f : Nat → Rat) :
    accum n (fun i => k * f i) = k * accum n f :=
  total_scalar (List.finRange n) k (fun i => f i.val)

theorem accum_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    accum n f = accum n g := by
  unfold accum total
  rw [List.map_congr_left (f := fun i : Fin n => f i.val)
    (g := fun i : Fin n => g i.val) (l := List.finRange n) (fun i _ => h _ i.isLt)]

theorem accum_zero (n : Nat) : accum n (fun _ => 0) = 0 :=
  total_zero (List.finRange n)

theorem accum_spike (n k : Nat) (c : Rat) :
    accum n (spike k c) = if k < n then c else 0 := by
  split
  next h =>
    let x : Fin n := ⟨k,h⟩
    have eq : (fun i : Fin n => spike k c i.val) =
        (fun i => c * Network.atVertex i x) := by
      funext i
      unfold spike Network.atVertex
      have iff : x = i ↔ i.val = k := ⟨fun e => congrArg Fin.val e.symm, fun e => Fin.ext e.symm⟩
      simp [iff] <;> split <;> grind
    have key := Network.Foster.eval (List.finRange n) (List.nodup_finRange n)
      (fun _ => c) x
    unfold accum
    rw [eq]
    rw [ite_eq_left (List.mem_finRange x)] at key
    exact key
  next h =>
    rw [← accum_zero n]
    apply accum_congr
    intro i hi
    exact ite_eq_right (by omega : i ≠ k)

theorem accum_cut (n p : Nat) (hp : p ≤ n) (c : Rat) :
    accum n (fun i => if i < p then c else 0) = (p : Rat) * c := by
  induction p with
  | zero => simp [accum_zero] <;> grind
  | succ p ih =>
    have eq : (fun i => if i < p+1 then c else 0) =
        (fun i => (if i < p then c else 0) + spike p c i) := by
      funext i
      unfold spike
      split <;> split <;> split <;> grind
    rw [eq, accum_add n (fun i => if i < p then c else 0) (spike p c),
      ih (by omega), accum_spike, ite_eq_left (by omega : p < n)]
    grind

/-- Twice the core edge count and twice the total edge count. -/
def defect (del : Bool) : Rat := if del then 1 else 0
def coreMass (p : Nat) (del : Bool) : Rat := (p : Rat) * (p - (1 : Rat)) - 2 * defect del
def tail (n p : Nat) : Rat := (n : Rat) - (p : Rat)
def mass (n p : Nat) (del : Bool) : Rat := coreMass p del + 2 * tail n p
def root (p : Nat) : Nat := p - 1
def base (p i : Nat) : Nat := min i (root p)
def height (p i : Nat) : Rat := (i : Rat) - (base p i : Rat)

/-- Difference of the two endpoint values (root minus vertex zero) in
    the deleted-edge core, for a target projected to k. -/
def gap (n p : Nat) (del : Bool) (k : Nat) : Rat :=
  if del then (2 * tail n p - spike k (mass n p del) (root p) +
    spike k (mass n p del) 0) / ((p : Rat) - 2) else 0

def rootBias (n p : Nat) (del : Bool) (k : Nat) : Rat :=
  2 * tail n p - defect del + gap n p del k
def zeroBias (n p : Nat) (del : Bool) (k : Nat) : Rat :=
  -defect del - gap n p del k

/-- p times an ungrounded core potential. Only three coordinates occur. -/
def potential (n p : Nat) (del : Bool) (k i : Nat) : Rat :=
  spike (root p) (rootBias n p del k) i + spike 0 (zeroBias n p del k) i -
    spike k (mass n p del) i

def coreTime (n p : Nat) (del : Bool) (k i : Nat) : Rat :=
  (potential n p del k i - potential n p del k k) / (p : Rat)

/-- Hitting times along a tail of length t joined to a core of mass c.
    x is the starting height and y is the target height. -/
def chainTime (c t x y : Rat) : Rat :=
  if x ≤ y then (y-x)*(c+y+x) else (x-y)*(2*t-x-y)

/-- All parameters, both directions, with no orientation restriction. -/
def time (n p : Nat) (del : Bool) (i j : Nat) : Rat :=
  coreTime n p del (base p j) (base p i) +
    chainTime (coreMass p del) (tail n p) (height p i) (height p j)

theorem base_core {i p : Nat} (hi : i < p) : base p i = i := by
  unfold base root
  omega

theorem base_chain {i p : Nat} (hi : root p ≤ i) : base p i = root p := by
  unfold base
  omega

theorem height_core {i p : Nat} (hi : i < p) : height p i = 0 := by
  unfold height
  rw [base_core hi, Rat.sub_self]

theorem root_lt {p : Nat} (hp : 2 ≤ p) : root p < p := by unfold root; omega

theorem root_pos {p : Nat} (hp : 2 ≤ p) : 0 < root p := by unfold root; omega

theorem root_next {p : Nat} (hp : 2 ≤ p) : root p + 1 = p := by unfold root; omega

theorem p_ne {p : Nat} (hp : 2 ≤ p) : (p : Rat) ≠ 0 := by
  have := Rat.natCast_pos.mpr (by omega : 0 < p)
  grind

theorem gap_law {n p k : Nat} (hd : 4 ≤ p) :
    gap n p true k * ((p : Rat) - 2) =
      2 * tail n p - spike k (mass n p true) (root p) + spike k (mass n p true) 0 := by
  have ne : (p : Rat) - 2 ≠ 0 := by
    have h : 0 < ((p-2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have e : p = (p-2) + 2 := by omega
    have er := congrArg (fun i : Nat => (i : Rat)) e
    grind
  unfold gap
  rw [ite_eq_left rfl,Rat.div_mul_cancel ne]

theorem potential_gap {n p k : Nat} (hd : 4 ≤ p) :
    potential n p true k (root p) - potential n p true k 0 =
      (p : Rat) * gap n p true k := by
  have h := gap_law (n := n) (k := k) hd
  have nr : root p ≠ 0 := by unfold root; omega
  unfold potential
  simp only [spike,rootBias,zeroBias,defect, nr,Ne.symm nr, ↓reduceIte] at *
  grind

theorem le_cast {i j : Nat} (h : i ≤ j) : (i : Rat) ≤ (j : Rat) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk]
  have hn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  grind

theorem height_succ {p i : Nat} (h : root p ≤ i) :
    height p (i+1) = height p i + 1 := by
  unfold height
  rw [base_chain h, base_chain (i := i+1) (by omega)]
  grind

theorem height_mono {p i j : Nat} (hp : 2 ≤ p) (h : i ≤ j) :
    height p i ≤ height p j := by
  by_cases hi : root p ≤ i
  · unfold height
    rw [base_chain hi, base_chain (i := j) (by omega)]
    have := le_cast h
    grind
  · rw [height_core (show i < p by unfold root at hi; omega)]
    have := le_cast (show base p j ≤ j by unfold base; omega)
    unfold height
    grind

theorem chain_diff (c t x y : Rat) :
    (x+1 ≤ y → chainTime c t (x+1) y - chainTime c t x y = -c-2*x-1) ∧
    (y ≤ x → chainTime c t (x+1) y - chainTime c t x y = 2*t-2*x-1) := by
  unfold chainTime
  constructor <;> intro h <;> split <;> split <;> grind

/-- On each edge, moving the start one step outwards saves the forward
    bridge cost for a farther target and adds the backward cost otherwise. -/
theorem time_diff {n p i j : Nat} (del : Bool) (hp : 2 ≤ p) (hi : root p ≤ i) :
    time n p del (i+1) j - time n p del i j =
      if i < j then -coreMass p del - 2 * height p i - 1
      else 2 * tail n p - 2 * height p i - 1 := by
  unfold time
  rw [base_chain hi, base_chain (i := i+1) (by omega),height_succ hi]
  have h := chain_diff (coreMass p del) (tail n p) (height p i) (height p j)
  split
  next lt =>
    have step := height_mono (p := p) hp (show i+1 ≤ j by omega)
    rw [height_succ hi] at step
    have := h.1 step
    grind
  next ge =>
    have := h.2 (height_mono (p := p) hp (show j ≤ i by omega))
    grind

theorem time_diag (n p : Nat) (del : Bool) (i : Nat) :
    time n p del i i = 0 := by
  unfold time coreTime chainTime
  rw [Rat.sub_self, Rat.div_def, Rat.zero_mul]
  split <;> grind

theorem core_diff {n p i j k : Nat} (del : Bool) (hp : 2 ≤ p) (hi : i < p) (hj : j < p) :
    (p : Rat) * (time n p del i k - time n p del j k - 1) =
      potential n p del (base p k) i - potential n p del (base p k) j - (p : Rat) := by
  unfold time coreTime
  rw [base_core hi, base_core hj, height_core hi, height_core hj]
  have div (x : Rat) : x / (p : Rat) * (p : Rat) = x := Rat.div_mul_cancel (p_ne hp)
  have a := div (potential n p del (base p k) i - potential n p del (base p k) (base p k))
  have b := div (potential n p del (base p k) j - potential n p del (base p k) (base p k))
  grind

theorem potential_sum {n p k : Nat} (del : Bool) (hp : 2 ≤ p) (hn : p ≤ n)
    (hk : k < p) :
    accum n (fun i => if i < p then potential n p del k i else 0) =
      -(p : Rat) * ((p : Rat)-1) := by
  have hr := root_lt hp
  have eq : (fun i => if i < p then potential n p del k i else 0) =
      potential n p del k := by
    funext i
    split
    · rfl
    next h =>
      have nr : i ≠ root p := by omega
      have nz : i ≠ 0 := by omega
      have nk : i ≠ k := by omega
      simp [potential,spike,nr,nz,nk] <;> grind
  rw [eq]
  unfold potential
  rw [accum_sub n (fun i => spike (root p) (rootBias n p del k) i +
      spike 0 (zeroBias n p del k) i) (spike k (mass n p del)),
    accum_add n (spike (root p) (rootBias n p del k)) (spike 0 (zeroBias n p del k)),
    accum_spike, accum_spike, accum_spike,
    ite_eq_left (show root p < n by omega), ite_eq_left (show 0 < n by omega),
    ite_eq_left (show k < n by omega)]
  unfold rootBias zeroBias mass coreMass
  grind

/-- For the complete core (including the would-be deleted edge), the
    row residual is exactly the indexed source term. -/
theorem complete_row {n p i k : Nat} (del : Bool) (hp : 2 ≤ p) (hn : p ≤ n)
    (hi : i < p) :
    accum n (fun j => if j < p ∧ i ≠ j then
      (p : Rat) * (time n p del i k - time n p del j k - 1) else 0) =
      (p : Rat) * potential n p del (base p k) i := by
  let v := potential n p del (base p k)
  have hk : base p k < p := by unfold base root; omega
  have eq : (fun j => if j < p ∧ i ≠ j then
      (p : Rat) * (time n p del i k - time n p del j k - 1) else 0) =
      (fun j => ((if j < p then v i - (p : Rat) else 0) -
        (if j < p then v j else 0)) + spike i (p : Rat) j) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [spike,hi] <;> grind
    · by_cases hj : j < p
      · simp only [spike,he,Ne.symm he,hj,ne_eq,not_false_eq_true,
          and_self, ↓reduceIte]
        rw [core_diff del hp hi hj]
        unfold v
        grind
      · simp [spike,he,hj] <;> grind
  rw [eq, accum_add n (fun j => (if j < p then v i - (p : Rat) else 0) -
      (if j < p then v j else 0)) (spike i (p : Rat)),
    accum_sub n (fun j => if j < p then v i - (p : Rat) else 0)
      (fun j => if j < p then v j else 0), accum_cut n p hn,
    accum_spike, ite_eq_left (show i < n by omega)]
  unfold v
  rw [potential_sum del hp hn hk]
  grind

#print axioms complete_row
#print axioms time_diff
end Lollipop.Graph.PathHit

