import Main

/-! Check all four rows in the second manuscript on actual graphs.
    Orders six and seven are the two special cases. -/
namespace Lollipop.Census
open Rank.SmallOrder
set_option maxHeartbeats 2000000

theorem instance_of_values {n w p d : Nat} {b : Bool} {G S U : Rat}
    (hn : 6 ≤ n) (eq :
       winner n = w ∧ size (second n) = p ∧ deleted n = d ∧ damaged (second n) = b ∧
       equation3 n (winner n) = G ∧
       (val n (second n)).value = S ∧ (val n (.D (deleted n))).value = U) :
    Podium n w p d b G S U := by
  obtain ⟨w',p',d',b',g',s',u'⟩ := eq
  have h := both_papers hn
  rw [g',s',u',w',p',d',b'] at h
  exact h

example : Podium 6 4 2 4 false 224 223 213 := order6
example : Podium 7 4 4 4 true (933/2) 432 432 := order7
example : Podium 8 5 4 5 false (4354/5) 842 825 := order8
example : Podium 9 5 6 5 false (7632/5) 1470 (4306/3) :=
  instance_of_values (by decide) (by decide +kernel)
example : Podium 12 7 7 7 true (42697/7) 5892 5892 :=
  instance_of_values (by decide) (by decide +kernel)
example : Podium 16 9 10 9 false (222196/9) (120804/5) 24143 :=
  instance_of_values (by decide) (by decide +kernel)
example : Podium 100 56 56 56 true (1518747835/7) (5854334056/27) (5854334056/27) :=
  instance_of_values (by decide) (by decide +kernel)
#print axioms instance_of_values
end Lollipop.Census
