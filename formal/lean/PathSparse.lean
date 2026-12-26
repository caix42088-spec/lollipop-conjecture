/-
  Every graph of order n ≥ 26 satisfying 2m(n−1) ≤ 3n² is strictly
  beaten by each of L(n, floor(n/2)) and D(n, floor(n/2)). Four explicit
  positive polynomials suffice, without any finite interval computation.
-/
import PathWiener
import PathHitRank
namespace Lollipop.Graph.PathHit
set_option maxHeartbeats 3500000

theorem half_polynomials {n p : Int} (hp : 13 ≤ p) (par : n = 2*p ∨ n = 2*p+1) :
    3*n^3*(n+1) < shifted n p - 36 ∧
    3*n^3*(n+1) < Rank.deleted n p := by
  let x := p-13
  have hx : 0 ≤ x := by unfold x; omega
  have x2 : 0 ≤ x^2 := Int.pow_nonneg hx
  have x3 : 0 ≤ x^3 := Int.pow_nonneg hx
  have x4 : 0 ≤ x^4 := Int.pow_nonneg hx
  have x5 : 0 ≤ x^5 := Int.pow_nonneg hx
  rcases par with eq|eq
  · subst n
    have a : shifted (2*p) p - 36 - 3*(2*p)^3*(2*p+1) =
        136710 + 159095*x + 40640*x^2 + 4353*x^3 + 214*x^4 + 4*x^5 := by
      unfold x shifted
      dsimp
      grind
    have b : Rank.deleted (2*p) p - 3*(2*p)^3*(2*p+1) =
        119196 + 155041*x + 40328*x^2 + 4345*x^3 + 214*x^4 + 4*x^5 := by
      unfold x Rank.deleted shifted sum6
      dsimp
      grind
    omega
  · subst n
    have a : shifted (2*p+1) p - 36 - 3*(2*p+1)^3*(2*p+1+1) =
        189132 + 192208*x + 46322*x^2 + 4735*x^3 + 223*x^4 + 4*x^5 := by
      unfold x shifted
      dsimp
      grind
    have b : Rank.deleted (2*p+1) p - 3*(2*p+1)^3*(2*p+1+1) =
        168420 + 187674*x + 45992*x^2 + 4727*x^3 + 223*x^4 + 4*x^5 := by
      unfold x Rank.deleted shifted sum6
      dsimp
      grind
    omega

theorem half_values {n p : Nat} (hn : 26 ≤ n) (e : p = n / 2) :
    (n : Rat)^3*(n+1) < 2*Rank.value n (.L p) ∧
    (n : Rat)^3*(n+1) < 2*Rank.value n (.D p) := by
  obtain ⟨a,b⟩ := half_polynomials (n := n) (p := p) (by omega) (by omega)
  have l : (p : Int)*(3*(n : Int)^3*(n+1)) < (Rank.score n (.L p)).num := by
    have h := Int.mul_lt_mul_of_pos_left a (by omega : 0 < (p : Int))
    change _ < (p : Int)*shifted n p + (-12)*(n : Int)
    grind
  have d : ((p : Int)-2)*(3*(n : Int)^3*(n+1)) < (Rank.score n (.D p)).num := by
    have h := Int.mul_lt_mul_of_pos_left b (by omega : 0 < (p : Int)-2)
    change _ < ((p : Int)-2)*Rank.deleted n p + 24*((n : Int)-p)
    grind
  have conv (x : Rank.Candidate) (pos : 0 < (Rank.score n x).den)
      (bound : (Rank.score n x).den*(3*(n : Int)^3*(n+1)) < (Rank.score n x).num) :
      (n : Rat)^3*(n+1) < 2*Rank.value n x := by
    have z := scaled_rank pos
    have t := Rat.intCast_lt_intCast.mpr bound
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_ofNat,
      Rat.intCast_natCast] at t
    have pp := Rat.intCast_pos.mpr pos
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pp)
    grind
  exact ⟨conv (.L p) (show 0 < (p : Int) by omega) l,
    conv (.D p) (show 0 < (p : Int)-2 by omega) d⟩

variable {V : Type} {A : V → V → Bool} {xs : List V}

theorem sparse_compare {n : Nat} (hn : 26 ≤ n) (g : Census.Valid A xs)
    (len : xs.length = n)
    (few : 2 * (edges A xs).length * (n-1) ≤ 3*n^2) :
    Census.HT g < Rank.value n (.L (n/2 : Nat)) ∧
    Census.HT g < Rank.value n (.D (n/2 : Nat)) := by
  have e := congrArg (fun i : Nat => (i : Rat)) (show n-1+1=n by omega)
  have er : ((n-1 : Nat) : Rat) = (n : Rat)-1 := by grind
  have h := le_cast few
  have f : 2 * ((edges A xs).length : Rat) * ((xs.length : Rat)-1) ≤
      3 * (xs.length : Rat)^2 := by
    rw [len,← er]
    grind
  have l := Network.ht_low_edges g f
  rw [len] at l
  have q := half_values hn rfl
  grind

/-- Both witnesses are actual connected graphs. The right-hand witness
    is not isomorphic to any ordinary lollipop by deleted_not_lollipop. -/
theorem sparse_beaten {n : Nat} (hn : 26 ≤ n) (g : Census.Valid A xs)
    (len : xs.length = n)
    (few : 2 * (edges A xs).length * (n-1) ≤ 3*n^2)
    (l : Census.Valid (model n (n/2) false) (List.finRange n))
    (d : Census.Valid (model n (n/2) true) (List.finRange n)) :
    Census.HT g < Census.HT l ∧ Census.HT g < Census.HT d := by
  obtain ⟨a,b⟩ := sparse_compare hn g len few
  have q := lower_L (by omega) (by omega) l
  have r := lower_D (by omega) (by omega) d
  grind

theorem sparse_witnesses {n : Nat} (hn : 26 ≤ n) (g : Census.Valid A xs)
    (len : xs.length = n)
    (few : 2 * (edges A xs).length * (n-1) ≤ 3*n^2) :
    Census.HT g < Census.HT (valid (n := n) (p := n/2) (del := false) (by simp)) ∧
    Census.HT g < Census.HT (valid (n := n) (p := n/2) (del := true) (by omega)) :=
  sparse_beaten hn g len few _ _

#print axioms half_values
#print axioms sparse_compare
#print axioms sparse_witnesses
end Lollipop.Graph.PathHit

