/-
  The resistance sum never exceeds the Wiener index of the path.
  Build a connected ordering one vertex at a time, with every new vertex
  adjacent to an old one. Distances are never needed as a primitive.
-/
import PathBound
namespace Lollipop.Network
open Local
set_option maxHeartbeats 2600000
variable {V : Type} {E : List (Edge V)}

theorem voltage_upper (con : Connected E) (u v x : V) :
    voltage con u v x ≤ resistance con u v := by
  have h := opposite (voltage_current con u v)
  have a := nonnegative con h (show reversed (voltage con u v) u u = 0 by
    unfold reversed; grind) x
  unfold reversed at a
  unfold resistance
  grind

theorem resistance_triangle (con : Connected E) (u x v : V) :
    resistance con u v ≤ resistance con u x + resistance con x v := by
  have a := transfer con u v u x
  have b := transfer con u v x v
  rw [voltage_zero con u v, voltage_zero con x v] at b
  have c := nonnegative con (voltage_current con u x) (voltage_zero con u x) v
  have d := voltage_upper con x v u
  unfold resistance at *
  grind

theorem resistance_diagonal (con : Connected E) (i : V) :
    resistance con i i = 0 := voltage_zero con i i

theorem resistance_edge (con : Connected E) {i j : V} (mem : (i,j) ∈ E) :
    resistance con i j ≤ 1 := by
  classical
  have h := voltage_current con i j (voltage con i j)
  rw [sum_perm (List.perm_cons_erase mem), sum_cons, voltage_zero] at h
  have s := (energy_zero_edges (E.erase (i,j)) (voltage con i j)).1
  change (voltage con i j i - voltage con i j j)*(voltage con i j i - voltage con i j j) +
    sumE (E.erase (i,j)) (test (voltage con i j) (voltage con i j)) =
      voltage con i j i - 0 at h
  rw [voltage_zero] at h
  unfold resistance
  by_cases he : voltage con i j i ≤ 1
  · exact he
  · have pos : 0 < voltage con i j i := by grind
    apply Rat.le_of_mul_le_mul_left _ pos
    grind

theorem edges_lower (con : Connected E) (xs : List V) (nd : xs.Nodup)
    (all : ∀ i, i ∈ xs) (o : V) : (xs.length : Rat) - 1 ≤ (E.length : Rat) := by
  have bound (D : List (Edge V)) (sub : ∀ e ∈ D, e ∈ E) :
      sumE D (fun e => resistance con e.1 e.2) ≤ (D.length : Rat) := by
    induction D with
    | nil => simp [sumE] <;> grind
    | cons e D ih =>
      have a := ih (fun e he => sub e (List.mem_cons_of_mem _ he))
      have b := resistance_edge con (i := e.1) (j := e.2) (sub e List.mem_cons_self)
      rw [sum_cons,List.length_cons]
      grind
  rw [← foster con xs nd all o]
  exact bound E (fun _ h => h)

inductive Grown (E : List (Edge V)) : List V → Prop where
  | start (i : V) : Grown E [i]
  | add {xs : List V} {x y : V} :
      Grown E xs → y ∈ xs → ((x,y) ∈ E ∨ (y,x) ∈ E) → Grown E (x::xs)

theorem crosses (con : Connected E) (xs : List V) {x y : V} (no : x ∉ xs) (yes : y ∈ xs) :
    ∃ a b, a ∉ xs ∧ b ∈ xs ∧ ((a,b) ∈ E ∨ (b,a) ∈ E) := by
  obtain ⟨P,path,sub⟩ := con x y
  induction path with
  | stop => exact absurd yes no
  | @next u v w P h ih =>
    by_cases hv : v ∈ xs
    · exact ⟨u,v,no,hv,Or.inl (sub _ List.mem_cons_self)⟩
    · exact ih hv yes (fun e he => sub _ (List.mem_cons_of_mem _ he))
  | @back u v w P h ih =>
    by_cases hv : v ∈ xs
    · exact ⟨u,v,no,hv,Or.inr (sub _ List.mem_cons_self)⟩
    · exact ih hv yes (fun e he => sub _ (List.mem_cons_of_mem _ he))

theorem grow (con : Connected E) (xs : List V) (nd : xs.Nodup)
    (all : ∀ i, i ∈ xs) (o : V) :
    ∃ ys, ys.Perm xs ∧ Grown E ys := by
  have extend (k : Nat) : ∀ ys : List V, ys.Nodup → o ∈ ys → Grown E ys →
      ys.length + k = xs.length → ∃ zs, zs.Perm xs ∧ Grown E zs := by
    induction k with
    | zero =>
      intro ys nod mem gr len
      obtain ⟨D,perm⟩ := split_sublist nod (E := xs) (fun e _ => all e)
      have l := perm.length_eq
      rw [List.length_append] at l
      have hd : D = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hd,List.append_nil] at perm
      exact ⟨ys,perm.symm,gr⟩
    | succ k ih =>
      intro ys nod mem gr len
      have ex : ∃ x, x ∉ ys := by
        apply Classical.byContradiction
        intro h
        obtain ⟨D,perm⟩ := split_sublist nd (E := ys)
          (fun e _ => Classical.byContradiction (fun he => h ⟨e,he⟩))
        have l := perm.length_eq
        rw [List.length_append] at l
        omega
      obtain ⟨x,hx⟩ := ex
      obtain ⟨a,b,ha,hb,edge⟩ := crosses con ys hx mem
      exact ih (a::ys) (List.nodup_cons.mpr ⟨ha,nod⟩) (List.mem_cons_of_mem _ mem)
        (.add gr hb edge) (by rw [List.length_cons]; omega)
  have pos : 0 < xs.length := List.length_pos_iff.mpr
    (fun eq => by have h := all o; rw [eq] at h; simp at h)
  exact extend (xs.length-1) [o] (by simp) (by simp) (.start o) (by simp; omega)

theorem Grown.estimates (con : Connected E) {xs : List V} (gr : Grown E xs) :
    (∀ i ∈ xs, ∀ j ∈ xs, resistance con i j ≤ (xs.length : Rat)-1) ∧
    (∀ i ∈ xs, 2*total xs (resistance con i) ≤ (xs.length : Rat)*((xs.length : Rat)-1)) ∧
    6*pairs (resistance con) xs ≤ (xs.length : Rat)^3-(xs.length : Rat) := by
  induction gr with
  | start x =>
    simp [total, pairs, resistance_diagonal] <;> grind
  | @add ys x y gr mem edge ih =>
    obtain ⟨diam,row,all⟩ := ih
    have xy : resistance con x y ≤ 1 := by
      rcases edge with h|h
      · exact resistance_edge con h
      · rw [resistance_symm]; exact resistance_edge con h
    have left : ∀ j ∈ ys, resistance con x j ≤ (ys.length : Rat) := by
      intro j hj
      have a := resistance_triangle con x y j
      have b := diam y mem j hj
      grind
    have right : ∀ j ∈ ys, resistance con j x ≤ (ys.length : Rat) :=
      fun j hj => by rw [resistance_symm]; exact left j hj
    have sum := total_mono ys (f := resistance con x)
      (g := fun i => resistance con x y + resistance con y i)
      (fun i => resistance_triangle con x y i)
    rw [total_add ys (fun _ => resistance con x y) (resistance con y), total_const] at sum
    have mul := Rat.mul_le_mul_of_nonneg_left xy
      (show 0 ≤ (ys.length : Rat) from Rat.natCast_nonneg)
    have sm : 2*total ys (resistance con x) ≤ (ys.length : Rat) * ((ys.length : Rat)+1) := by
      have a := row y mem
      grind
    rw [List.length_cons]
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj
      rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
      · rw [resistance_diagonal]
        have hn : 0 ≤ (ys.length : Rat) := Rat.natCast_nonneg
        grind
      · have a := left j hj'; grind
      · have a := right i hi'; grind
      · have a := diam i hi' j hj'; grind
    · intro i hi
      rw [cons_total]
      rcases List.mem_cons.mp hi with eq|hi
      · subst i; rw [resistance_diagonal]; grind
      · have a := right i hi
        have b := row i hi
        grind
    · rw [pairs]
      grind

theorem pairs_perm_resistance (con : Connected E) {xs ys : List V} (h : ys.Perm xs) :
    pairs (resistance con) ys = pairs (resistance con) xs := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [pairs,pairs,Census.total_perm h,ih]
  | swap a b zs =>
    simp only [pairs,cons_total]
    rw [resistance_symm con a b]
    grind
  | trans _ _ ih jh => exact ih.trans jh

variable {A : V → V → Bool} {xs : List V}

theorem wiener_bound (g : Census.Valid A xs) :
    6 * kirchhoff g ≤ (xs.length : Rat)^3 - (xs.length : Rat) := by
  cases xs with
  | nil => simp [kirchhoff,pairs] <;> grind
  | cons o xs =>
    obtain ⟨ys,e,gr⟩ := grow g.con _ g.nd g.full o
    have h := (gr.estimates g.con).2.2
    rw [pairs_perm_resistance g.con e, e.length_eq] at h
    exact h

theorem ht_coarse (g : Census.Valid A xs) :
    6 * Census.HT g ≤ 2 * ((Graph.edges A xs).length : Rat) *
      ((xs.length : Rat)^3 - (xs.length : Rat)) := by
  have a := ht_linear g 0
  have b := Rat.mul_le_mul_of_nonneg_left (wiener_bound g)
    (show 0 ≤ ((Graph.edges A xs).length : Rat) from Rat.natCast_nonneg)
  grind

/-- Substitution of S_N into 2mK-K²/C(n). Instead of proving monotonicity
    separately, take the tangent at mean pair resistance (n+1)/3. -/
theorem ht_wiener (g : Census.Valid A xs) (hn : 2 ≤ xs.length) :
    18 * Census.HT g ≤ (6 * ((Graph.edges A xs).length : Rat) - (xs.length : Rat) - 1) *
      ((xs.length : Rat)^3 - (xs.length : Rat)) := by
  obtain ⟨o,ho⟩ := List.exists_mem_of_ne_nil xs (List.length_pos_iff.mp (by omega))
  have m := edges_lower g.con xs g.nd g.full o
  have n := Rat.intCast_le_intCast.mpr (show (2 : Int) ≤ xs.length by omega)
  simp only [Rat.intCast_natCast,Rat.intCast_ofNat] at n
  let a := ((xs.length : Rat)+1) / 3
  have eq : a*3 = (xs.length : Rat)+1 := Rat.div_mul_cancel (by decide)
  have nn : 0 ≤ 2 * ((Graph.edges A xs).length : Rat) - 2*a := by grind
  have h := ht_linear g a
  have b := Rat.mul_le_mul_of_nonneg_left (wiener_bound g) nn
  have c := twice_count (xs.length : Rat)
  have id : 3 * ((2 * ((Graph.edges A xs).length : Rat) - 2*a) *
        ((xs.length : Rat)^3 - (xs.length : Rat))) + 18*pairCount xs.length*a^2 =
      (6 * ((Graph.edges A xs).length : Rat) - (xs.length : Rat) - 1) *
        ((xs.length : Rat)^3 - (xs.length : Rat)) := by
    clear h b
    grind
  rw [← id]
  grind

/-- Low-edge regime used before the block reduction. -/
theorem ht_low_edges (g : Census.Valid A xs)
    (few : 2 * ((Graph.edges A xs).length : Rat) * ((xs.length : Rat)-1) ≤
      3 * (xs.length : Rat)^2) :
    2 * Census.HT g ≤ (xs.length : Rat)^3 * ((xs.length : Rat)+1) := by
  have h := ht_coarse g
  have nn : 0 ≤ (xs.length : Rat) := Rat.natCast_nonneg
  have a := Rat.mul_le_mul_of_nonneg_right few
    (Rat.mul_nonneg nn (show 0 ≤ (xs.length : Rat)+1 by grind))
  grind

#print axioms resistance_triangle
#print axioms wiener_bound
#print axioms ht_wiener
#print axioms ht_low_edges
end Lollipop.Network

