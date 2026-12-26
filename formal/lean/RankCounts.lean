import RankTags
import RankRareCount
namespace Lollipop.Rank.Phase
set_option maxHeartbeats 2400000

theorem approximants (X : Nat) :
    ∃ q : Nat, ∃ p : Int, X ≤ q ∧ Approx q p ∧ Primitive q p := by
  let a : Rare.Point := (16,9)
  have s : Rare.seed a := .inl rfl
  have aux (j : Nat) :
      r (Rare.orbit a j).1 (Rare.orbit a j).2 = -5 ∧
      Primitive (Rare.orbit a j).1 (Rare.orbit a j).2 := by
    induction j with
    | zero => exact ⟨by decide,4,-7,by decide⟩
    | succ j ih =>
      obtain ⟨e,x,y,id⟩ := ih
      rw [Rare.orbit]
      refine ⟨(Rare.preserve _).trans e,3*x-y,2*y-5*x,?_⟩
      simp only [Rare.step]
      grind
  obtain ⟨u,v,_⟩ := Rare.orbit_rare s X
  have g := Rare.quadratic_growth s X
  have f := Int.sq_nonneg (X:Int)
  obtain ⟨e,d⟩ := aux X
  refine ⟨(Rare.orbit a X).1.toNat,(Rare.orbit a X).2,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ (Rare.orbit a X).1)]
  exact ⟨⟨u,v,e⟩,d⟩

theorem packing {l : List Nat} (nd : l.Nodup) (f : Nat → Int) {D : Int}
    (nn : 0 ≤ D) (cap : ∀ i ∈ l, 0 ≤ f i ∧ 7*f i ≤ D)
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i=j) :
    7*(l.length:Int) ≤ D+7 := by
  let g := fun i => (f i).toNat
  have distinct : (l.map g).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj h e
    have a := cap i hi
    have b := cap j hj
    unfold g at e
    exact h (inj i hi j hj (by omega))
  have sub : l.map g ⊆ List.range (D.toNat/7+1) := by
    intro u h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have b := cap i hi
    apply List.mem_range.mpr
    unfold g
    omega
  have c := distinct.length_le_of_subset sub
  rw [List.length_map,List.length_range] at c
  omega

theorem complement {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length+(l.filter fun i => !f i).length=l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

def test (m s : Int) (i : Nat) := decide (cut (i+8) m s)

def count (m s : Int) (X : Nat) := (List.range X).countP (test m s)

variable {q T X : Nat} {p m s : Int}

theorem block (a : Approx q p) (pr : Primitive q p) (start : q ≤ T)
    (c : m=1 ∨ m=2) (e : s=0 ∨ s=3) :
    let b := ((List.range q).countP (fun i => test m s (T+i)):Int)
    m*(2*q+p)-83 ≤ 7*b ∧ 7*b ≤ m*(2*q+p)+83 := by
  obtain ⟨Y,P,y,b,_⟩ := approximants (3*(T+8+q))
  let f := fun i => test m s (T+i)
  let u := fun i : Nat => tag ((T:Int)+8) q p Y P ((T:Int)+i+8)
  have x := a.large
  have pp := a.positive
  obtain ⟨_,pw⟩ := bounds a
  have bd (i : Nat) (ri : i < q) :
      -3 ≤ u i ∧ u i ≤ (q:Int)+3 ∧
      (f i = true → 7*u i ≤ m*(2*q+p)+55) ∧
      (f i = false → m*(2*q+p)-55 ≤ 7*u i) := by
    have h := tag_range (T:=(T:Int)+8) (n:=(T:Int)+i+8) a b
      (by omega) (by omega) (by omega) (by omega) c e
    simp only [f,test,Int.natCast_add,decide_eq_true_eq,decide_eq_false_iff_not]
    exact h
  have unique (i j : Nat) (hi : i < q) (hj : j < q) (h : u i = u j) : i=j := by
    have g := tag_injective pr (by omega) (by omega) (by omega) (by omega) h
    omega
  let pos := (List.range q).filter f
  let neg := (List.range q).filter (fun i => !f i)
  have l₁ : pos.Nodup := List.nodup_range.sublist List.filter_sublist
  have l₂ : neg.Nodup := List.nodup_range.sublist List.filter_sublist
  have h₁ : 7*(pos.length:Int) ≤ m*(2*q+p)+76+7 := by
    apply packing l₁ (fun i => u i+3)
    · rcases c with rfl|rfl <;> omega
    · intro i hi
      obtain ⟨r,g⟩ := List.mem_filter.mp hi
      obtain ⟨l,_,t,_⟩ := bd i (List.mem_range.mp r)
      have h := t g
      omega
    · intro i hi j hj eq
      exact unique i j (List.mem_range.mp (List.mem_filter.mp hi).1)
        (List.mem_range.mp (List.mem_filter.mp hj).1) (by omega)
  have h₂ : 7*(neg.length:Int) ≤ 7*(q:Int)-m*(2*q+p)+76+7 := by
    apply packing l₂ (fun i => (q:Int)+3-u i)
    · rcases c with rfl|rfl <;> omega
    · intro i hi
      obtain ⟨r,g⟩ := List.mem_filter.mp hi
      obtain ⟨_,l,_,t⟩ := bd i (List.mem_range.mp r)
      have h := t (by simpa using g)
      omega
    · intro i hi j hj eq
      exact unique i j (List.mem_range.mp (List.mem_filter.mp hi).1)
        (List.mem_range.mp (List.mem_filter.mp hj).1) (by omega)
  have eq : pos.length+neg.length=q := (complement (List.range q) f).trans List.length_range
  dsimp only
  rw [List.countP_eq_length_filter]
  change m*(2*q+p)-83 ≤ 7*(pos.length:Int) ∧ 7*(pos.length:Int) ≤ _
  omega


/-- Explicit discrepancy for the cumulative integer predicates, on
    n=8,...,X+7. A full block costs at most 83 in the sevenfold count,
    and fewer than two blocks remain at the beginning. -/
theorem discrepancy (a : Approx q p) (pr : Primitive q p)
    (c : m=1 ∨ m=2) (e : s=0 ∨ s=3) (X : Nat) :
    let err := 7*(q:Int)*count m s X - m*(2*q+p)*X
    (-(83*(X:Int)+14*(q:Int)^2)) ≤ err ∧ err ≤ 83*(X:Int)+14*(q:Int)^2 := by
  dsimp only
  have x := a.large
  have pp := a.positive
  obtain ⟨_,pw⟩ := bounds a
  by_cases h : X < 2*q
  · have t : count m s X ≤ X := Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)
    have b : 0 ≤ m*(2*q+p) ∧ m*(2*q+p) ≤ 7*(q:Int) := by
      rcases c with rfl|rfl <;> omega
    have v := Int.mul_le_mul_of_nonneg_right b.2 (Int.natCast_nonneg X)
    have z := Int.mul_nonneg b.1 (Int.natCast_nonneg X)
    have g := Int.mul_le_mul_of_nonneg_left (by omega : (X:Int) ≤ 2*q) (by omega : 0 ≤ 7*(q:Int))
    have l := Int.mul_nonneg (by omega : 0 ≤ 7*(q:Int)) (Int.natCast_nonneg (count m s X))
    have u := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr t) (by omega : 0 ≤ 7*(q:Int))
    grind
  · let T := X-q
    have v : q ≤ T := by omega
    have f : T+q=X := by omega
    have step := block a pr v c e
    have b₁ := Int.mul_le_mul_of_nonneg_left step.1 (Int.natCast_nonneg q)
    have b₂ := Int.mul_le_mul_of_nonneg_left step.2 (Int.natCast_nonneg q)
    have ih := discrepancy a pr c e T
    have id : count m s X = count m s T + (List.range q).countP (fun i => test m s (T+i)) := by
      unfold count
      rw [← f,List.range_add,List.countP_append,List.countP_map]
      rfl
    rw [id,Int.natCast_add,show (X:Int)=(T:Int)+q by omega]
    grind
termination_by X
decreasing_by omega

#print axioms block
#print axioms discrepancy
end Lollipop.Rank.Phase
