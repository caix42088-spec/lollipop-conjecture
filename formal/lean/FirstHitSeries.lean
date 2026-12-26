import Expectation
/-!
First-arrival probabilities on the nonnegative integers. The defining
recursion averages over a uniformly chosen neighbour and stops at t.
Two convergent series certify the mass and its first moment.
-/
namespace Lollipop.Census.WalkLaw
open Local Network
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {xs : List V}

def firstHit (A : V → V → Bool) (xs : List V) (t : V) : Nat → V → Rat
  | 0, i => if i=t then 1 else 0
  | k+1, i => if i=t then 0 else mean A xs i (firstHit A xs t k)

theorem difference (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    firstHit A xs t (k+1) i = survival A xs t k i - survival A xs t (k+1) i := by
  induction k generalizing i with
  | zero =>
    have q : firstHit A xs t 0 = plusScaled (fun _ => 1) (-1) (survival A xs t 0) := by
      funext j;rw [firstHit,plusScaled,survival];split <;> grind
    rw [firstHit,survival,survival,q,mean_linear A xs i _ (-1) _]
    split
    · grind
    next h => rw [mean_const (degree_pos g h)];grind
  | succ k ih =>
    have q : firstHit A xs t (k+1) =
        plusScaled (survival A xs t k) (-1) (survival A xs t (k+1)) := by
      funext j;rw [ih,plusScaled];grind
    have id : survival A xs t (k+1) i = if i=t then 0 else mean A xs i (survival A xs t k) := rfl
    have id₂ : survival A xs t (k+2) i = if i=t then 0 else mean A xs i (survival A xs t (k+1)) := rfl
    rw [firstHit,q,mean_linear A xs i _ (-1) _,id₂,id]
    split <;> grind

theorem nonnegative_mass (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    0 ≤ firstHit A xs t k i := by
  cases k with
  | zero => rw [firstHit];split <;> grind
  | succ k => rw [difference g];have := survival_step g t k i;grind

def massSum (A : V → V → Bool) (xs : List V) (t : V) (k : Nat) (i : V) :=
  total (List.range (k+1)) (fun j => firstHit A xs t j i)

def firstMoment (A : V → V → Bool) (xs : List V) (t : V) (k : Nat) (i : V) :=
  total (List.range (k+1)) (fun j => (j:Rat)*firstHit A xs t j i)

private theorem add_range (f : Nat → Rat) (k : Nat) :
    total (List.range (k+1)) f = total (List.range k) f + f k := by
  rw [List.range_succ]
  generalize List.range k = ys
  induction ys with
  | nil => simp [total] <;> grind
  | cons i ys ih => rw [List.cons_append,cons_total,cons_total,ih];grind

theorem mass_tail (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    massSum A xs t k i + survival A xs t k i = 1 := by
  unfold massSum
  induction k with
  | zero =>
    rw [add_range,firstHit,survival]
    simp only [List.range_zero,total,List.map_nil,List.sum_nil];split <;> grind
  | succ k ih => rw [add_range,difference g];grind

theorem moment_tail (g : Valid A xs) (t : V) (k : Nat) (i : V) :
    firstMoment A xs t k i + (k:Rat)*survival A xs t k i = truncated A xs t k i := by
  unfold firstMoment
  induction k with
  | zero => rw [add_range,truncated];simp [total] <;> grind
  | succ k ih => rw [add_range,difference g,increment g];grind

theorem comparison (g : Valid A xs) (t : V) (i : V) {a k : Nat} (h : a ≤ k) :
    truncated A xs t a i - (a:Rat)*survival A xs t k i ≤ firstMoment A xs t k i := by
  induction k with
  | zero => have := moment_tail g t 0 i;rw [show a=0 by omega];grind
  | succ k ih =>
    by_cases e : a=k+1
    · rw [e];have := moment_tail g t (k+1) i;grind
    have u := ih (by omega)
    have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
      (nonnegative_mass g t (k+1) i)
    unfold firstMoment at u ⊢
    rw [add_range]
    rw [difference g] at p ⊢
    grind

theorem probability_one (g : Valid A xs) (t : V) :
    ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ i,
      1-ε < massSum A xs t k i ∧ massSum A xs t k i ≤ 1 := by
  intro ε pos
  obtain ⟨K,u⟩ := eventual_hit g t ε pos
  refine ⟨K,fun k hk i => ?_⟩
  have := u k hk i
  have := mass_tail g t k i
  grind

theorem first_moment (g : Valid A xs) (t : V) :
    ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ i,
      Census.time g i t-ε < firstMoment A xs t k i ∧ firstMoment A xs t k i ≤ Census.time g i t := by
  intro ε pos
  have hp : 0 < ε/2 := by grind
  obtain ⟨a,ea⟩ := expectation g t (ε/2) hp
  have d : 0 < (a:Rat)+1 := by have := Rat.natCast_nonneg (a:=a);grind
  obtain ⟨b,eb⟩ := eventual_hit g t (ε/2/(a+1:Rat)) ((Rat.lt_div_iff d).mpr (by grind))
  refine ⟨a+b,fun k hk i => ?_⟩
  have q := ea a (by omega) i
  have s := eb k (by omega) i
  have w := (Rat.lt_div_iff d).mp s.2
  have u := comparison g t i (by omega : a ≤ k)
  have y := moment_tail g t k i
  have l := (truncation_error g t k i).1
  have p := Rat.mul_nonneg (Rat.natCast_nonneg (a:=k)) s.1
  grind

#print axioms nonnegative_mass
#print axioms probability_one
#print axioms first_moment
end Lollipop.Census.WalkLaw
