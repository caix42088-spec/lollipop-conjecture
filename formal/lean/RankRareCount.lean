import RankRare

/-! An elementary effective density-zero estimate for the exceptional row. -/
namespace Lollipop.Rank.Rare
open SmallOrder
set_option maxHeartbeats 1300000

def hits (X : Nat) := (List.range (X+1)).filter fun n =>
  decide (8 ≤ n ∧ runner n (K n) = Entry.L (K n+2))

private def terms (x : Point) (m : Nat) :=
  (List.range m).map (fun j => (orbit x j).1.toNat)

private def cover (m : Nat) :=
  terms (16,9) m ++ terms (25,14) m ++ terms (34,19) m

theorem quadratic_growth {x : Point} (s : seed x) (j : Nat) :
    (j: Int)^2 + 2*(j:Int) + 5 ≤ (orbit x j).1 := by
  induction j with
  | zero => rcases s with rfl|rfl|rfl <;> decide
  | succ j ih =>
    have g := growth s j
    have q := Int.sq_nonneg (j:Int)
    have id : ((j+1:Nat):Int)^2+2*((j+1:Nat):Int)+5 =
      (j:Int)^2+4*(j:Int)+8 := by rw [Int.natCast_add,Int.natCast_one];grind
    omega

theorem unbounded (X : Nat) :
    ∃ n : Nat, X < n ∧ 8 ≤ n ∧ runner n (K n) = Entry.L (K n+2) := by
  let x : Point := (16,9)
  have s : seed x := .inl rfl
  have h := quadratic_growth s X
  have p := Int.sq_nonneg (X:Int)
  have a := (orbit_rare s X).1
  refine ⟨(orbit x X).1.toNat,by omega,by omega,?_⟩
  exact (runner_orbits _ (by omega)).mpr ⟨x,X,s,by omega⟩

theorem count_bound (X : Nat) : (hits X).length ≤ 3*X.sqrt := by
  have sub : hits X ⊆ cover X.sqrt := by
    intro n hn
    obtain ⟨r,h⟩ := List.mem_filter.mp hn
    have u := List.mem_range.mp r
    obtain ⟨l,w⟩ := of_decide_eq_true h
    obtain ⟨x,j,s,e⟩ := (runner_orbits n l).mp w
    have f := quadratic_growth s j
    have z := Nat.lt_succ_sqrt X
    have lj : (j+1)*(j+1) < X.sqrt.succ * X.sqrt.succ := by
      have id : (((j+1)*(j+1):Nat):Int) = (j:Int)^2+2*(j:Int)+1 := by
        rw [Int.natCast_mul,Int.natCast_add,Int.natCast_one]; grind
      omega
    have y := Nat.mul_self_lt_mul_self_iff.mp lj
    have m : n ∈ terms x X.sqrt := by
      apply List.mem_map.mpr
      exact ⟨j,List.mem_range.mpr (by omega),by rw [e,Int.toNat_natCast]⟩
    unfold cover
    rcases s with rfl|rfl|rfl <;> simp [m]
  have nd : (hits X).Nodup := List.nodup_range.sublist List.filter_sublist
  have g := nd.length_le_of_subset sub
  simp only [cover,terms,List.length_append,List.length_map,List.length_range] at g
  omega

/-- For every inverse precision k, the exceptional proportion up to X
    is at most 1/k as soon as X ≥ 9k². -/
theorem density_zero (k X : Nat) (hx : (3*k)*(3*k) ≤ X) :
    k*(hits X).length ≤ X := by
  have b := count_bound X
  have h : 3*k ≤ X.sqrt := by
    have q := Nat.lt_succ_sqrt X
    have w := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt hx q)
    omega
  calc
    _ ≤ k*(3*X.sqrt) := Nat.mul_le_mul_left k b
    _ = (3*k)*X.sqrt := by grind
    _ ≤ X.sqrt*X.sqrt := Nat.mul_le_mul_right _ h
    _ ≤ X := Nat.sqrt_le X

#print axioms unbounded
#print axioms density_zero
end Lollipop.Rank.Rare
