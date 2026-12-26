import Global
import PathHitExact

/-! Equation (3) of the first manuscript for the actual winning graph.
    The hypotheses on the bridge directions follow from the integer
    optimizer at every order at least six. -/
namespace Lollipop.Census
open Graph Graph.PathHit Graph.PathHit.Correction
set_option maxHeartbeats 2500000

/-- S and Q in (3) are given in closed form with the common denominator six.
    The identities for their successive differences are in path_sums. -/
def equation3 (n p : Nat) : Rat :=
  let t := (n:Rat)-p
  let h := (p:Rat)-1
  let C := (p:Rat)*h/2
  let S := (sum6 n ((n:Int)-p):Rat)/6
  let Q := (weight6 n ((n:Int)-p):Rat)/6
  2*(C+t)*S-Q+h*C+t*h^2+t*h*((p:Rat)+2)/p

theorem value_eq_equation3 {n p : Nat} (hp : 2 ≤ p) :
    Rank.value n (.L p) = equation3 n p := by
  change ((Rank.Z n p).num : Rat)/((p:Int):Rat)/6 = _
  rw [Rank.Z_num,score_numerator]
  dsimp only [equation3]
  simp only [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
    Rat.intCast_pow,Rat.intCast_ofNat]
  have pp : 0 < (p:Rat) := Rat.natCast_pos.mpr (by omega)
  have nz := Rat.ne_of_gt pp
  have eq (a : Rat) : a/p* (p:Rat) = a := Rat.div_mul_cancel nz
  apply Rat.le_antisymm
  all_goals
    apply Rat.le_of_mul_le_mul_right _ pp
    rw [show ∀ a : Rat, a/(p:Rat)/6*p = a/6 by
      intro a; have := eq a; grind]
    rw [show ∀ a b : Rat, (a+b/(p:Rat))*p = a*p+b by
      intro a b; have := eq b;grind]
    grind

theorem winner_range {n : Nat} (hn : 6 ≤ n) :
    2 ≤ winner n ∧ winner n ≤ n ∧
    4*((n:Int)-winner n) ≤ (winner n:Int)*(winner n*(winner n-1)-2*((n:Int)-winner n)+2) := by
  by_cases h : n ≤ 10
  · rcases (show n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      decide +kernel
  obtain ⟨l,r,_⟩ := unique_optimum (n:=n) (by omega)
  unfold winner
  exact ⟨by omega,by omega,orientation (by omega) (by omega)⟩

theorem winner_equation3 {n : Nat} (hn : 6 ≤ n) :
    actual n (.L (winner n)) = equation3 n (winner n) := by
  obtain ⟨hp,fit,dir⟩ := winner_range hn
  exact (L_exact hp fit dir _).trans (value_eq_equation3 hp)

variable {V : Type} {A : V → V → Bool} {xs : List V} {n : Nat}

theorem maximum_equation3 (hn : 6 ≤ n) (c : Claims n) (g : Valid A xs) (len : xs.length = n) :
    HT g ≤ equation3 n (winner n) ∧
      (HT g = equation3 n (winner n) ↔ IsModel A xs n (winner n) false) := by
  rw [← winner_equation3 hn]
  exact max_unique c g len

theorem six_equation3 :
    winner 6 = 4 ∧ equation3 6 4 = 224 ∧ actual 6 (.L 4) = 224 := by
  have e : winner 6 = 4 := by decide +kernel
  have q : equation3 6 4 = 224 := by decide +kernel
  have t := winner_equation3 (n:=6) (by decide)
  rw [e,q] at t
  exact ⟨e,q,t⟩

#print axioms winner_equation3
#print axioms maximum_equation3
#print axioms six_equation3


end Lollipop.Census

