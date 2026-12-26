/-
  A symmetric loop-free Boolean adjacency table and its edge list.
  The forward direction of step_iff tests the individual equations against
  arbitrary grounded potentials. The converse uses Kronecker indicators.
-/
import Existence
import Local

namespace Lollipop.Graph
set_option maxHeartbeats 1500000
variable {V : Type}

def edges (A : V → V → Bool) : List V → List (Network.Edge V)
  | [] => []
  | x :: xs => ((xs.filter (A x)).map (fun y => (x,y))) ++ edges A xs

def Step (A : V → V → Bool) (xs : List V) (t : V) (f : V → Rat) : Prop :=
  f t = 0 ∧ ∀ i, i ≠ t →
    Local.total xs (fun j => if A i j then f i else 0) =
    Local.total xs (fun j => if A i j then f j + 1 else 0)

theorem sum_star (A : V → V → Bool) (xs : List V) (x : V)
    (g : Network.Edge V → Rat) :
    Network.sumE ((xs.filter (A x)).map (fun y => (x,y))) g =
      Local.total xs (fun y => if A x y then g (x,y) else 0) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [Local.cons_total]
    cases he : A x y <;>
      simp [he, Network.sum_cons, ih, Rat.zero_add]

theorem sum_edges (A : V → V → Bool) (xs : List V) (g : Network.Edge V → Rat) :
    Network.sumE (edges A xs) g =
      Local.pairs (fun x y => if A x y then g (x,y) else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [edges, Network.sum_append, sum_star, ih, Local.pairs]

def residual (A : V → V → Bool) (xs : List V) (f : V → Rat) (i : V) :=
  Local.total xs (fun j => if A i j then f i else 0) -
  Local.total xs (fun j => if A i j then f j + 1 else 0)

theorem weak_residual {A : V → V → Bool} (xs : List V) (f ψ : V → Rat)
    (sym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = false) :
    Network.sumE (edges A xs) (Network.test f ψ) -
    Network.sumE (edges A xs) (Network.weight ψ) =
      Local.total xs (fun i => residual A xs f i * ψ i) := by
  let w := fun i j => ψ i * ((if A i j then f i else 0) -
      (if A i j then f j + 1 else 0))
  have wd : ∀ i, w i i = 0 := by
    intro i
    simp [w,diag] <;> grind
  have lhs := Network.Foster.sub (edges A xs) (Network.test f ψ) (Network.weight ψ)
  change Network.sumE (edges A xs) _ =
    Network.sumE (edges A xs) _ - Network.sumE (edges A xs) _ at lhs
  rw [← lhs, sum_edges]
  have eq : (fun x y => if A x y then
      Network.test f ψ (x,y) - Network.weight ψ (x,y) else 0) =
      (fun i j => w i j + w j i) := by
    funext i j
    unfold w Network.test Network.weight
    rw [sym j i]
    cases A i j <;> simp <;> grind
  rw [eq, ← Local.double_sum xs w wd]
  have row : (fun i => Local.total xs (w i)) =
      (fun i => residual A xs f i * ψ i) := by
    funext i
    unfold w residual
    rw [Local.total_scalar xs (ψ i) (fun j => (if A i j then f i else 0) -
      (if A i j then f j + 1 else 0))]
    have s := Network.Foster.sub xs (fun j => if A i j then f i else 0)
      (fun j => if A i j then f j + 1 else 0)
    change Local.total xs _ = Local.total xs _ - Local.total xs _ at s
    rw [s, Rat.mul_comm]
  rw [row]

theorem step_iff {A : V → V → Bool} {xs : List V} {t : V} {f : V → Rat}
    (sym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = false)
    (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    Step A xs t f ↔ Network.Hitting (edges A xs) t f := by
  classical
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro ψ ht
    have row : ∀ i, residual A xs f i * ψ i = 0 := by
      intro i
      by_cases eq : i = t
      · rw [eq, ht, Rat.mul_zero]
      · unfold residual
        rw [h.2 i eq, Rat.sub_self, Rat.zero_mul]
    have zero : Local.total xs (fun i => residual A xs f i * ψ i) = 0 := by
      rw [show (fun i => residual A xs f i * ψ i) = (fun _ => 0) from funext row]
      exact Network.form_zero (F := fun g => Local.total xs g) (by
        intro u a v
        dsimp only
        unfold Network.plusScaled
        rw [Local.total_add xs u (fun i => a * v i), Local.total_scalar xs a v])
    have eq := weak_residual xs f ψ sym diag
    rw [zero] at eq
    grind
  · intro h
    refine ⟨h.1,?_⟩
    intro i hi
    let ψ := fun j => Network.atVertex j i
    have ht : ψ t = 0 := by simp [ψ,Network.atVertex,hi]
    have key := weak_residual xs f ψ sym diag
    have val := Network.Foster.eval xs nd (residual A xs f) i
    rw [ite_eq_left (all i)] at val
    change Local.total xs (fun j => residual A xs f j * ψ j) = residual A xs f i at val
    rw [h.2 ψ ht, val] at key
    unfold residual at key
    grind

#print axioms step_iff
end Lollipop.Graph

