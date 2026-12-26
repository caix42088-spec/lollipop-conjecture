import Score
namespace Lollipop.Census
open Graph Local
set_option maxHeartbeats 2000000
variable {V : Type} {A : V → V → Bool} {xs ys : List V}

def eye : Nat → Mat Bool
  | 0 => []
  | n+1 => (true :: List.replicate n false) :: (eye n).map (false :: ·)

theorem eye_ok [DecidableEq V] (nd : xs.Nodup) :
    eye xs.length = tab (fun i j => decide (i=j)) xs := by
  induction xs with
  | nil => rfl
  | cons x vs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have neg (i : V) (h : i ∈ vs) : x ≠ i := by intro e; exact n (e ▸ h)
    have line : vs.map (fun i => decide (x=i)) = List.replicate vs.length false := by
      have a : vs.map (fun i => decide (x=i)) = vs.map (fun _ => false) :=
        List.map_congr_left (by intro i hi; simp [neg i hi])
      rw [a]
      clear a
      generalize vs = zs
      induction zs with
      | nil => rfl
      | cons _ _ u => simp [List.replicate_succ,u]
    rw [List.length_cons,eye,ih d]
    simp only [tab,List.map_cons,decide_true,line,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp [Ne.symm (neg i hi)]

/-- Multiply the first-step equations by a single common positive denominator.
    A certificate uses a row per target, one numerator for every start. -/
def left (x : Nat) : List Bool → Nat
  | [] => 0
  | b::bs => (if b then x else 0) + left x bs
def right (d : Nat) : List Bool → List Nat → Nat
  | b::bs,y::ys => (if b then y+d else 0) + right d bs ys
  | _,_ => 0

def rowOK (d : Nat) (m : Adj) (diag : List Bool) (h : List Nat) : Bool :=
  every (fun a b x => if b then x == 0 else left x a == right d a h) m diag h
def agrees (d : Nat) (m : Adj) (h : Mat Nat) : Bool :=
  0 < d && shape m.length h && each (rowOK d m) (eye m.length) h

theorem lhs (xs : List V) (b : V → Bool) (x d : Nat) (hd : 0 < (d : Rat)) :
    total xs (fun i => if b i then (x:Rat)/d else 0) * d =
      (left x (xs.map b) : Rat) := by
  induction xs with
  | nil => simp [total,left] <;> grind
  | cons y xs ih =>
    rw [cons_total,List.map_cons,left,Rat.add_mul,ih,Rat.natCast_add]
    cases b y <;> simp [Rat.div_mul_cancel (show (d:Rat) ≠ 0 by grind)] <;> grind

theorem rhs (xs : List V) (b : V → Bool) (f : V → Nat) (d : Nat) (hd : 0 < (d : Rat)) :
    total xs (fun i => if b i then (f i:Rat)/d + 1 else 0) * d =
      (right d (xs.map b) (xs.map f) : Rat) := by
  induction xs with
  | nil => simp [total,right] <;> grind
  | cons y xs ih =>
    rw [cons_total,List.map_cons,List.map_cons,right,Rat.add_mul,ih,Rat.natCast_add]
    cases b y <;> simp [Rat.add_mul,Rat.div_mul_cancel (show (d:Rat) ≠ 0 by grind)] <;> grind

theorem correct (g : Valid A xs) (e : ys.Perm xs) {d : Nat} {F : V → V → Nat}
    (h : agrees d (tab A ys) (tab F ys) = true) :
    ∀ i j, time g i j * (d:Rat) = F j i := by
  classical
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hd : 0 < (d:Rat) := Rat.natCast_pos.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp h₁).1)
  have le : (tab A ys).length = ys.length := by simp [tab]
  rw [le,eye_ok (e.nodup_iff.mpr g.nd)] at h₂
  have all (i : V) := e.mem_iff.mpr (g.full i)
  intro i j
  have row := each_ok h₂ j (all j)
  have point (a : V) := every_ok row a (all a)
  have st : Step A ys j (fun k => (F j k:Rat)/d) := by
    constructor
    · have hz : F j j = 0 := by simpa using point j
      have z := Rat.div_mul_cancel (a:=(F j j:Rat)) (b:=(d:Rat)) (by grind)
      change (F j j:Rat)/d = 0
      rw [hz] at z ⊢
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hd <;> grind
    · intro a ha
      have eq : left (F j a) (ys.map (A a)) = right d (ys.map (A a)) (ys.map (F j)) := by
        simpa [Ne.symm ha] using point a
      have l := lhs ys (A a) (F j a) d hd
      have r := rhs ys (A a) (F j) d hd
      rw [eq] at l
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [l,r]; grind) hd)
        (Rat.le_of_mul_le_mul_right (by rw [l,r]; grind) hd)
  rw [exact_time g e j _ st i]
  exact Rat.div_mul_cancel (by grind)

def joinMax : List Nat → Mat Nat → Nat
  | i::is,r::rs => max i (r.headD 0) + joinMax is rs
  | _,_ => 0

def points : Nat → Mat Nat → Nat
  | n+1,r::rs => joinMax r.tail rs + points n (rs.map List.tail)
  | _,_ => 0

theorem scaled_max {i j : Nat} {x y d : Rat} (hd : 0 < d)
    (a : x*d = i) (b : y*d = j) : max x y * d = (max i j : Nat) := by
  have t : ((i:Rat) ≤ (j:Rat)) ↔ i ≤ j := Rat.natCast_le_natCast
  have l : x ≤ y ↔ i ≤ j := by
    rw [← t, ← a, ← b]
    exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd),
      fun h => Rat.le_of_mul_le_mul_right h hd⟩
  rw [Rat.max_def]
  split
  · rename_i h
    rw [Nat.max_eq_right (l.mp h),b]
  · rename_i h
    have hi : ¬ i ≤ j := fun a => h (l.mpr a)
    rw [Nat.max_eq_left (by omega),a]

theorem joinMax_ok (F : V → V → Nat) (T : V → V → Rat) (x : V) (xs zs : List V)
    {d : Rat} (hd : 0 < d) (matchH : ∀ i j, T i j * d = F j i) :
    total zs (cost T x) * d =
      (joinMax (zs.map (F x)) (zs.map (fun i => F i x :: xs.map (F i))) : Rat) := by
  induction zs with
  | nil => simp [total,joinMax] <;> grind
  | cons a zs ih =>
    rw [cons_total,Rat.add_mul,ih,List.map_cons,List.map_cons,joinMax,Rat.natCast_add]
    have hv := scaled_max hd (matchH a x) (matchH x a)
    have sym : max (T a x) (T x a) = max (T x a) (T a x) := by
      rw [Rat.max_def,Rat.max_def]; split <;> split <;> grind
    rw [sym] at hv
    exact congrArg (· + _) hv

theorem points_ok (F : V → V → Nat) (T : V → V → Rat) (vs : List V)
    {d : Rat} (hd : 0 < d) (matchH : ∀ i j, T i j * d = F j i) :
    pairs (cost T) vs * d = (points vs.length (tab F vs) : Rat) := by
  induction vs with
  | nil => simp [pairs,tab,points] <;> grind
  | cons x vs ih =>
    rw [pairs,Rat.add_mul,ih,joinMax_ok F T x vs vs hd matchH]
    simp only [tab,List.map_cons,List.length_cons,points,List.tail_cons,List.map_map,
      Function.comp_def,Rat.natCast_add]

theorem certify (g : Valid A xs) (e : ys.Perm xs) {d : Nat} {h : Mat Nat}
    (ok : agrees d (tab A ys) h = true) :
    HT g * (d:Rat) = (points ys.length h : Rat) := by
  have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1)
  have hd := Rat.natCast_pos.mpr (of_decide_eq_true k.1 : 0 < d)
  have len : (tab A ys).length = ys.length := by simp [tab]
  rw [len] at k
  obtain ⟨F,rfl⟩ := realize_tab (e.nodup_iff.mpr g.nd) (fun i => e.mem_iff.mpr (g.full i)) k.2
  unfold HT
  rw [← cost_perm e]
  exact points_ok _ _ _ hd (correct g e ok)
#print axioms certify
end Lollipop.Census
