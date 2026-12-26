import RankReport

namespace Lollipop.Rank.SmallOrder
set_option maxHeartbeats 1500000

private theorem threshold {n k : Int} (hn : 145 ≤ n) (hk : 0 ≤ k)
    (h₀ : 0 ≤ r n k) (h₁ : r n (k+1) < 0) :
    3*k-3 ≤ r n k ↔ 0 ≤ g n k := by
  obtain ⟨_,a,b,_,_⟩ := window hn hk h₀ h₁
  constructor
  · intro h
    apply Classical.byContradiction
    intro neg
    have v := step_down (by omega : 11 ≤ n) a.1 (by omega : g n k < 0)
    have w := Z_up hn a b h
    unfold Below at w
    rw [Z_num,Z_num] at w
    exact Int.lt_asymm w v
  · intro h
    apply Classical.byContradiction
    intro neg
    have v := step_up (by omega : 11 ≤ n) a.1 h
    have w := Z_down hn a b (by omega)
    unfold Below at w
    rw [Z_num,Z_num] at w
    exact Int.lt_asymm w v

private theorem bounded : (List.range 139).all (fun i =>
    decide (win (i+6) (K (i+6)) = Entry.L (choose (i+6)).toNat)) = true := by
  decide +kernel

theorem champion (n : Nat) (hn : 6 ≤ n) :
    win n (K n) = Entry.L (choose n).toNat := by
  by_cases h : n < 145
  · have u := List.all_eq_true.mp bounded (n-6) (List.mem_range.mpr (by omega))
    have c := of_decide_eq_true u
    simp only [show n-6+6=n by omega,show ((n-6:Nat):Int)+6=(n:Int) by omega] at c
    exact c
  obtain ⟨a, _, b, c⟩ := pivot_bounds (n:=(n:Int)) (by omega)
  rw [← K_pivot] at a b c
  have t := threshold (by omega : 145 ≤ (n:Int)) (by omega) b c
  have e := R_r b
  unfold win choose optimum
  rw [← K_pivot]
  apply congrArg Entry.L
  split <;> split <;> omega

#print axioms champion
end Lollipop.Rank.SmallOrder
