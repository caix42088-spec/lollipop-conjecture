import RankRareCount

/-! Logarithmic count of the exceptional orders. The unit λ=(5+√21)/2
    is represented in the quadratic ring by its coefficients on 1, λ.
    The comparison λ^j ≤ X is an integer sign test followed by squaring. -/
namespace Lollipop.Rank.Rare
open SmallOrder
set_option maxHeartbeats 1400000

/-- (u,v) represents u+vλ. Multiplication by λ uses λ²=5λ−1. -/
def unitPower : Nat → Point
  | 0 => (1,0)
  | j+1 => (-(unitPower j).2, (unitPower j).1+5*(unitPower j).2)

def tr (j : Nat) := 2*(unitPower j).1+5*(unitPower j).2

def powerLE (j X : Nat) :=
  0 ≤ 2*(X:Int)-tr j ∧ 21*(unitPower j).2^2 ≤ (2*(X:Int)-tr j)^2

theorem unit_norm (j : Nat) : (tr j)^2-21*(unitPower j).2^2 = 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold tr at *
    rw [unitPower]
    dsimp only
    grind

theorem positive_coeff (j : Nat) :
    0 ≤ (unitPower j).2 ∧ 0 < (unitPower j).1+2*(unitPower j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [unitPower]
    dsimp only
    omega

theorem power_test {X : Nat} (hx : 2 ≤ X) (j : Nat) : powerLE j X ↔ tr j ≤ X := by
  have n := unit_norm j
  have x : 2 ≤ (X:Int) := by omega
  unfold powerLE
  constructor
  · rintro ⟨_,e⟩
    by_cases l : tr j ≤ X
    · exact l
    have m := Int.mul_nonneg (by omega : 0 ≤ (X:Int)) (by omega : 0 ≤ tr j-(X:Int)-1)
    grind
  · intro e
    have m := Int.mul_nonneg (by omega : 0 ≤ (X:Int)) (by omega : 0 ≤ (X:Int)-tr j)
    exact ⟨by omega,by grind⟩

theorem trace_identity (j : Nat) :
    (orbit (10,1) j).1 = 5*tr j ∧
    (orbit (10,1) j).2 = (unitPower j).1+13*(unitPower j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold tr at *
    rw [orbit,unitPower]
    simp only [step]
    omega

theorem trace_step (j : Nat) : tr j < tr (j+1) := by
  have p := (order (x:=(10,1)) (y:=step (10,1)) (by unfold before; decide) j).1
  rw [← shift] at p
  have a := trace_identity j
  have b := trace_identity (j+1)
  omega

theorem trace_mono {i j : Nat} (h : i ≤ j) : tr i ≤ tr j := by
  induction j with
  | zero => rw [show i=0 by omega]; omega
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; omega
    have f := ih (by omega)
    have g := trace_step j
    omega

theorem trap {x : Point} (s : seed x) (j : Nat) :
    tr j < (orbit x j).1 ∧ (orbit x j).1 < tr (j+3) := by
  have pp := positive_coeff j
  have z : 0 < tr j := by unfold tr; omega
  have a := trace_identity j
  have g : before (10,1) x := by rcases s with rfl|rfl|rfl <;> unfold before <;> decide
  have h := (order g j).1
  let y : Point := (5*x.1,5*x.2)
  have sy : (orbit y j).1 = 5*(orbit x j).1 ∧ (orbit y j).2 = 5*(orbit x j).2 := by
    clear pp z a h
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih => rw [orbit,orbit]; simp only [step]; omega
  have big : before y (step (step (step (10,1)))) := by
    unfold y
    rcases s with rfl|rfl|rfl <;> unfold before <;> decide
  have b := (order big j).1
  rw [← shift,← shift,← shift] at b
  have c := trace_identity (j+1+1+1)
  change tr j < (orbit x j).1 ∧ (orbit x j).1 < tr (j+1+1+1)
  omega


private def pick (i : Nat) : Point :=
  if i%3=0 then (16,9) else if i%3=1 then (25,14) else (34,19)

private theorem picked (i : Nat) : seed (pick i) := by
  unfold pick seed
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem index {x : Point} (s : seed x) (j : Nat) :
    ∃ i, pick i = x ∧ i/3 = j := by
  rcases s with rfl|rfl|rfl
  · exact ⟨3*j,by unfold pick; rw [ite_eq_left (by omega : 3*j%3=0)],by omega⟩
  · exact ⟨3*j+1,by unfold pick; split <;> first | omega | split <;> first | rfl | omega,by omega⟩
  · exact ⟨3*j+2,by unfold pick; split <;> first | omega | split <;> first | rfl | omega,by omega⟩

private def entryAt (i : Nat) := (orbit (pick i) (i/3)).1.toNat

private theorem different (i j : Nat) (eq : entryAt i = entryAt j) : i=j := by
  have h := (orbit_rare (picked i) (i/3)).1
  have g := (orbit_rare (picked j) (j/3)).1
  unfold entryAt at eq
  obtain ⟨a,b⟩ := disjoint (i:=i/3) (j:=j/3) (picked i) (picked j) (by omega)
  have rem (k : Nat) : (pick k).1 = 16+9*((k%3:Nat):Int) := by
    unfold pick
    split <;> first | omega | split <;> omega
  have u := rem i
  rw [a,rem] at u
  omega

theorem log_interval {X j : Nat} (hx : 2 ≤ X) (lo : powerLE j X) (hi : ¬powerLE (j+1) X) :
    3*j ≤ (hits X).length + 6 ∧ (hits X).length ≤ 3*j+3 := by
  rw [power_test hx] at lo hi
  have nd : ((List.range (3*(j-2))).map entryAt).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i k _ _ h eq
    exact h (different i k eq)
  have sub : (List.range (3*(j-2))).map entryAt ⊆ hits X := by
    intro n hn
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp hn
    have q := List.mem_range.mp r
    have p := (orbit_rare (picked i) (i/3)).1
    have c := (trap (picked i) (i/3)).2
    have b := trace_mono (i:=i/3+3) (j:=j) (by omega)
    have t : 8 ≤ entryAt i := by unfold entryAt; omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by unfold entryAt; omega),decide_eq_true ?_⟩
    refine ⟨t,(runner_orbits _ t).mpr ⟨pick i,i/3,picked i,?_⟩⟩
    unfold entryAt
    omega
  have nd' : (hits X).Nodup := List.nodup_range.sublist List.filter_sublist
  have sub' : hits X ⊆ (List.range (3*(j+1))).map entryAt := by
    intro n hn
    obtain ⟨r,h⟩ := List.mem_filter.mp hn
    have c := List.mem_range.mp r
    obtain ⟨l,w⟩ := of_decide_eq_true h
    obtain ⟨x,k,s,e⟩ := (runner_orbits n l).mp w
    have b := (trap s k).1
    have u : k < j+1 := by
      by_cases eq : k < j+1
      · exact eq
      have z := trace_mono (i:=j+1) (j:=k) (by omega)
      omega
    obtain ⟨i,pi,di⟩ := index s k
    apply List.mem_map.mpr
    exact ⟨i,List.mem_range.mpr (by omega),by unfold entryAt; rw [pi,di,e,Int.toNat_natCast]⟩
  have a := nd.length_le_of_subset sub
  have b := nd'.length_le_of_subset sub'
  rw [List.length_map,List.length_range] at a b
  omega

theorem log_count (X : Nat) (hx : 2 ≤ X) :
    ∃ j : Nat, powerLE j X ∧ ¬powerLE (j+1) X ∧
      3*j ≤ (hits X).length + 6 ∧ (hits X).length ≤ 3*j+3 := by
  have f (x : Nat) (h : 2 ≤ x) : ∃ j, tr j ≤ (x:Int) ∧ (x:Int) < tr (j+1) := by
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases e : x=1
      · subst x
        exact ⟨0,by decide⟩
      obtain ⟨i,a,b⟩ := ih (by omega)
      by_cases t : ((x+1:Nat):Int) < tr (i+1)
      · exact ⟨i,by omega,t⟩
      have w := trace_step (i+1)
      exact ⟨i+1,by omega,by omega⟩
  obtain ⟨i,a,b⟩ := f X hx
  have g := (power_test hx i).mpr a
  have s : ¬powerLE (i+1) X := by rw [power_test hx]; omega
  exact ⟨i,g,s,log_interval hx g s⟩

#print axioms unit_norm
#print axioms positive_coeff
#print axioms log_count
end Lollipop.Rank.Rare