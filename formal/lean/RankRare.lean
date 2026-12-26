import RankReport

/-! The fourth row as three disjoint integer recurrences. -/
namespace Lollipop.Rank.Rare
set_option maxHeartbeats 1800000

abbrev Point := Int × Int

def step (x : Point) : Point := (2*x.1+5*x.2,x.1+3*x.2)
def back (x : Point) : Point := (3*x.1-5*x.2,2*x.2-x.1)
def orbit (x : Point) : Nat → Point
  | 0 => x
  | j+1 => step (orbit x j)
def rare (n p : Int) : Prop := r n p = -5 ∨ r n p = -3
instance (n p : Int) : Decidable (rare n p) := by unfold rare; infer_instance

def seed (x : Point) : Prop := x=(16,9) ∨ x=(25,14) ∨ x=(34,19)
def fourth (n : Int) := 10*pivot n-n-2 < r n (pivot n)

theorem preserve (x : Point) : r (step x).1 (step x).2 = r x.1 x.2 := by
  unfold step r
  dsimp
  grind

theorem forward_back (x : Point) : step (back x) = x := by
  apply Prod.ext <;> simp only [step,back] <;> omega

theorem recurrence (x : Point) (j : Nat) :
    (orbit x (j+2)).1 = 5*(orbit x (j+1)).1 - (orbit x j).1 := by
  simp only [orbit,step]
  omega

theorem starts :
    ((orbit (16,9) 0).1,(orbit (16,9) 1).1) = (16,77) ∧
    ((orbit (25,14) 0).1,(orbit (25,14) 1).1) = (25,120) ∧
    ((orbit (34,19) 0).1,(orbit (34,19) 1).1) = (34,163) := by decide +kernel

variable {n p : Int}

theorem range (hn : 11 ≤ n) (hp : 0 < p) (h : rare n p) :
    7*p < 4*n ∧ 5*n < 9*p := by
  unfold rare at h
  have hi : 5*n < 9*p := by
    apply Classical.byContradiction
    intro neg
    have a := Int.mul_nonneg (by omega : 0 ≤ 5*n-9*p) (by omega : 0 ≤ 5*n+14*p)
    have b := Int.sq_nonneg p
    have e : 25*r n p=(5*n-9*p)*(5*n+14*p)+p^2 := by unfold r; grind
    omega
  refine ⟨?_,hi⟩
  apply Classical.byContradiction
  intro neg
  have a := Int.mul_nonneg (by omega : 0 ≤ 7*p-4*n) (by omega : 0 ≤ 4*n+11*p)
  have b := Int.mul_nonneg (by omega : 0 ≤ p-7) (by omega : 0 ≤ p+7)
  have e : -16*r n p=(7*p-4*n)*(4*n+11*p)+3*((p-7)*(p+7))+147 := by unfold r; grind
  omega

theorem index_unique (hn : 11 ≤ n) (hp : 0 < p) (h : rare n p) :
    p = pivot n + 1 := by
  obtain ⟨l,u⟩ := range hn hp h
  obtain ⟨a, _, b, c⟩ := pivot_bounds hn
  unfold rare at h
  have e := shift_r n (p-1)
  rw [show p-1+1=p by omega] at e
  by_cases le : p ≤ pivot n
  · have t := root_mono hn (by omega : n ≤ 2*p) le
    omega
  by_cases ge : pivot n+1 ≤ p-1
  · have t := root_mono hn (by omega : n ≤ 2*(pivot n+1)) ge
    omega
  omega

private theorem tiny : ∀ x y : Fin 11, 0 < x.val → 0 < y.val →
    rare x.val y.val →
    ((x.val,y.val) = (1,1) ∨ (x.val,y.val) = (3,2) ∨
     (x.val,y.val) = (5,3) ∨ (x.val,y.val) = (7,4)) := by
  decide +kernel

private theorem tiny_int (hn : 0 < n) (hm : n ≤ 10) (hp : 0 < p) (hp' : p ≤ n)
    (h : rare n p) : (n=1 ∧ p=1) ∨ (n=3 ∧ p=2) ∨ (n=5 ∧ p=3) ∨ (n=7 ∧ p=4) := by
  have v := tiny ⟨n.toNat,by omega⟩ ⟨p.toNat,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ n),Int.toNat_of_nonneg (by omega : 0 ≤ p),
    Prod.mk.injEq] at v
  have w := v h
  omega

theorem descend {n p : Int} (hn : 11 ≤ n) (hp : 0 < p) (h : rare n p) :
    ∃ x j, seed x ∧ orbit x j = (n,p) := by
  obtain ⟨l,u⟩ := range hn hp h
  let a := 3*n-5*p
  let b := 2*p-n
  have f : step (a,b) = (n,p) := forward_back (n,p)
  have g := preserve (a,b)
  rw [f] at g
  have ht : rare a b := by
    change r n p = r a b at g
    unfold rare at *
    omega
  by_cases sm : a ≤ 10
  · have t := tiny_int (by omega) sm (by omega) (by omega) ht
    refine ⟨(n,p),0,?_,rfl⟩
    unfold seed
    simp only [Prod.mk.injEq]
    omega
  obtain ⟨x,j,s,e⟩ := descend (n:=a) (p:=b) (by omega) (by omega) ht
  exact ⟨x,j+1,s,by rw [orbit,e,f]⟩
termination_by n.toNat
decreasing_by omega


theorem orbit_rare {x : Point} (s : seed x) (j : Nat) :
    11 ≤ (orbit x j).1 ∧ 0 < (orbit x j).2 ∧ rare (orbit x j).1 (orbit x j).2 := by
  induction j with
  | zero => rcases s with rfl|rfl|rfl <;> decide
  | succ j ih =>
    rw [orbit]
    have e := preserve (orbit x j)
    refine ⟨?_,?_,?_⟩
    · simp only [step]; omega
    · simp only [step]; omega
    · unfold rare at *
      omega

theorem characterize (hn : 8 ≤ n) :
    fourth n ↔ ∃ x j, seed x ∧ (orbit x j).1 = n := by
  constructor
  · intro h
    by_cases l : 11 ≤ n
    · obtain ⟨a,_,_,b⟩ := pivot_bounds l
      obtain ⟨x,j,s,e⟩ := descend l (by omega : 0 < pivot n+1) ((fourth_row b).mp h)
      exact ⟨x,j,s,congrArg Prod.fst e⟩
    · have e : n=8 ∨ n=9 ∨ n=10 := by omega
      rcases e with rfl|rfl|rfl <;> unfold fourth at h <;>
        exact False.elim ((by decide +kernel : ¬ _) h)
  · rintro ⟨x,j,s,rfl⟩
    obtain ⟨l,u,r⟩ := orbit_rare s j
    have e := index_unique l u r
    unfold fourth
    apply (fourth_row (pivot_bounds l).2.2.2).mpr
    rw [← e]
    exact r

def before (x y : Point) := x.1 < y.1 ∧ x.2 < y.2

theorem order {x y : Point} (h : before x y) (j : Nat) : before (orbit x j) (orbit y j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [orbit,orbit]
    unfold before at *
    simp only [step]
    omega

theorem shift (x : Point) (j : Nat) : orbit x (j+1) = orbit (step x) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

theorem interlace (j : Nat) :
    (orbit (16,9) j).1 < (orbit (25,14) j).1 ∧
    (orbit (25,14) j).1 < (orbit (34,19) j).1 ∧
    (orbit (34,19) j).1 < (orbit (16,9) (j+1)).1 := by
  rw [shift]
  exact ⟨(order (x:=(16,9)) (y:=(25,14)) (by unfold before; decide) j).1,
    (order (x:=(25,14)) (y:=(34,19)) (by unfold before; decide) j).1,
    (order (x:=(34,19)) (y:=step (16,9)) (by unfold before; decide) j).1⟩

theorem growth {x : Point} (s : seed x) (j : Nat) :
    2*(orbit x j).1 < (orbit x (j+1)).1 := by
  obtain ⟨_,h,_⟩ := orbit_rare s j
  rw [orbit]
  simp only [step]
  omega


private theorem increasing (x : Point) (s : seed x) (i j : Nat) (h : i ≤ j) :
    (orbit x i).1 ≤ (orbit x j).1 := by
  induction j with
  | zero => rw [show i=0 by omega]; omega
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; omega
    have g := growth s j
    have p := (orbit_rare s j).1
    have u := ih (by omega)
    omega

private theorem separate {x y : Point} (sx : seed x) (sy : seed y)
    {i j : Nat} (h : i < j) : (orbit x i).1 < (orbit y j).1 := by
  have a := interlace i
  have b := interlace (i+1)
  have f := increasing y sy (i+1) j h
  rcases sx with rfl|rfl|rfl <;> rcases sy with rfl|rfl|rfl <;> omega

theorem disjoint {x y : Point} (sx : seed x) (sy : seed y) {i j : Nat}
    (e : (orbit x i).1 = (orbit y j).1) : x = y ∧ i = j := by
  have h : i=j := by
    by_cases l : i < j
    · have g := separate sx sy l; omega
    by_cases u : j < i
    · have g := separate sy sx u; omega
    omega
  subst j
  have a := interlace i
  refine ⟨?_,rfl⟩
  rcases sx with rfl|rfl|rfl <;> rcases sy with rfl|rfl|rfl <;> first | rfl | omega

open SmallOrder

theorem runner_fourth (n : Nat) (hn : 8 ≤ n) :
    runner n (K n) = Entry.L (K n+2) ↔ fourth n := by
  by_cases h : 11 ≤ n
  · obtain ⟨a,_,b,_⟩ := pivot_bounds (n:=(n:Int)) (by omega)
    rw [← K_pivot] at a b
    have e := R_r b
    have h₃ : (R n (K n) ≤ 10*K n-n-2) = (r n (K n) ≤ 10*(K n:Int)-n-2) := propext (by omega)
    unfold fourth runner
    simp only [h₃]
    rw [← K_pivot,ite_eq_right (by omega : n ≠ 6),ite_eq_right (by omega : n ≠ 7)]
    split
    · simp only [Entry.L.injEq]; omega
    split
    · simp only [Entry.L.injEq]; omega
    split
    · constructor
      · intro e; contradiction
      · intro e; omega
    · constructor
      · intro _; omega
      · intro _; rfl
  have e : n=8 ∨ n=9 ∨ n=10 := by omega
  rcases e with rfl|rfl|rfl <;> unfold fourth <;> decide +kernel

theorem runner_orbits (n : Nat) (hn : 8 ≤ n) :
    runner n (K n) = Entry.L (K n+2) ↔ ∃ x j, seed x ∧ (orbit x j).1 = n :=
  (runner_fourth n hn).trans (characterize (by omega))

#print axioms characterize
#print axioms interlace
#print axioms disjoint
#print axioms runner_orbits
end Lollipop.Rank.Rare
