/-
  Segment additivity for arbitrary finite graph retractions. The graph
  hypotheses here are entirely combinatorial. A block projection fixes
  both ends of every edge it does not collapse. Exactly one projection
  keeps each edge. There is no assumption on paths of the random walk.
-/
import Local
import Network
namespace Lollipop.Assembly
open Local Network
set_option maxHeartbeats 2000000
variable {V A B : Type}

theorem sum_congr (xs : List A) {f g : A → Rat} (h : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem sum_zero (xs : List A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [cons_total,ih]; grind

theorem sum_sub (xs : List A) (f g : A → Rat) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons i xs ih => simp only [cons_total, ih]; grind

theorem sum_swap (xs : List A) (ys : List B) (f : A → B → Rat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = total ys (fun _ => 0); rw [sum_zero]
  | cons x xs ih =>
    simp only [cons_total, ih]
    rw [total_add ys (f x) (fun y => total xs (fun x => f x y))]

theorem sum_append' (xs ys : List A) (f : A → Rat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => rw [List.cons_append,cons_total,cons_total,ih]; grind

theorem sum_ge (xs : List A) (f : A → Rat) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total xs f ∧ (total xs f = 0 → ∀ x ∈ xs, f x = 0) := by
  induction xs with
  | nil => exact ⟨by change (0:Rat) ≤ 0; decide,by simp⟩
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    obtain ⟨b,c⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [cons_total]
    refine ⟨Rat.add_nonneg a b, ?_⟩
    intro hz j hj
    rcases List.mem_cons.mp hj with rfl|hm
    · grind
    · exact c (by grind) j hm

structure Piece (E : List (Edge V)) where
  proj : V → V
  ports : List V
  distinct : ports.Nodup
  port : ∀ i, proj i ∈ ports
  fixes : ∀ i ∈ ports, proj i = i
  retract : ∀ e ∈ E, proj e.1 = proj e.2 ∨ (proj e.1 = e.1 ∧ proj e.2 = e.2)

variable {E : List (Edge V)} (H : V → V → Rat)

def Solves (E : List (Edge V)) (H : V → V → Rat) :=
  ∀ y, Hitting E y (fun x => H x y)

theorem restricted (hit : Solves E H) (b : Piece E) (y : V) :
    ∀ e ∈ E, H (b.proj e.1) (b.proj y) - H (b.proj e.2) (b.proj y) =
      H (b.proj e.1) y - H (b.proj e.2) y := by
  let f := fun i => H i y
  let g := fun i => H i (b.proj y)
  let w := fun i => f (b.proj i) - g (b.proj i)
  let ψ := fun i => w i - w y
  have t : ψ (b.proj y) = 0 := by
    unfold ψ w
    rw [b.fixes _ (b.port y)]
    grind
  have eq : total E (test f ψ) = total E (test g ψ) :=
    ((hit y).2 ψ (by unfold ψ; grind)).trans (((hit (b.proj y)).2 ψ t).symm)
  have a : total E (test w w) = 0 := by
    have h : total E (test w w) = total E (fun e => test f ψ e - test g ψ e) := by
      apply sum_congr
      intro e he
      unfold test ψ w
      rcases b.retract e he with h|⟨h₁,h₂⟩
      · rw [h]; grind
      · rw [h₁,h₂]; grind
    rw [h,sum_sub E (test f ψ) (test g ψ),eq]
    grind
  have nn : ∀ e ∈ E, 0 ≤ test w w e := by
    intro e _
    have := square (w e.1 - w e.2)
    unfold test
    grind
  intro e he
  have q := (sum_ge E _ nn).2 a e he
  have eqw : w e.1 = w e.2 := by
    unfold test at q
    by_cases h : w e.1 ≤ w e.2
    · by_cases h' : w e.1 = w e.2
      · exact h'
      · have t := Rat.mul_pos (show 0 < w e.2 - w e.1 by grind)
          (show 0 < w e.2 - w e.1 by grind)
        grind
    · have t := Rat.mul_pos (show 0 < w e.1 - w e.2 by grind)
        (show 0 < w e.1 - w e.2 by grind)
      grind
  unfold w f g at eqw
  grind

variable [DecidableEq V]

def keeps (b : Piece E) (e : Edge V) : Rat :=
  if b.proj e.1 = b.proj e.2 then 0 else 1

def Covers (bs : List (Piece E)) : Prop :=
  ∀ e ∈ E, total bs (fun b => keeps b e) = 1

/-- Exact additivity of directed hitting costs. Proof via the weak
    equations on lifted test functions and a walk in the original graph. -/
theorem segment_sum (hit : Solves E H) (con : Connected E)
    {bs : List (Piece E)} (cov : Covers bs) (x y : V) :
    H x y = total bs (fun b => H (b.proj x) (b.proj y)) := by
  let F := fun i (b : Piece E) => H (b.proj i) (b.proj y)
  let G := fun i => H i y - total bs (F i)
  have step : ∀ e ∈ E, G e.1 = G e.2 := by
    intro e he
    have r : total bs (fun b => F e.1 b - F e.2 b) =
        total bs (fun b => (H e.1 y - H e.2 y)*keeps b e) := by
      apply sum_congr
      intro b _
      unfold F keeps
      rw [restricted H hit b y e he]
      split
      · grind
      · obtain ⟨u,v⟩ := (b.retract e he).resolve_left (by assumption)
        rw [u,v]
        grind
    rw [sum_sub bs (F e.1) (F e.2),total_scalar bs _ (fun b => keeps b e),cov e he] at r
    unfold G
    grind
  obtain ⟨p,path,sub⟩ := con x y
  have edge := walk_equal path G (fun e he => step e (sub e he))
  have z : total bs (F y) = 0 := by
    rw [← sum_zero bs]
    exact sum_congr _ (fun b _ => (hit _).1)
  have hy : H y y = 0 := (hit y).1
  unfold G at edge
  rw [z,hy] at edge
  change H x y = total bs (F x)
  grind


def W (i j : V) : Rat := max (H i j) (H j i)

omit [DecidableEq V] in
theorem Wsym (i j : V) : W H i j = W H j i := by
  unfold W
  rw [Rat.max_def,Rat.max_def]
  split <;> split <;> grind

omit [DecidableEq V] in
theorem Wdiag (hit : Solves E H) (i : V) : W H i i = 0 := by
  have h : H i i = 0 := (hit i).1
  unfold W
  rw [h,Rat.max_def]
  split <;> rfl

theorem max_sum (hit : Solves E H) (con : Connected E)
    {bs : List (Piece E)} (cov : Covers bs) (x y : V) :
    W H x y ≤ total bs (fun b => W H (b.proj x) (b.proj y)) := by
  unfold W
  rw [segment_sum H hit con cov x y,segment_sum H hit con cov y x,Rat.max_def]
  split <;> apply total_mono <;> intro b <;> rw [Rat.max_def] <;> split <;> grind

def mark (x i : V) : Rat := if x = i then 1 else 0

theorem mark_sum (xs : List V) (no : xs.Nodup) (x : V) (f : V → Rat) :
    total xs (fun i => mark x i * f i) = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    obtain ⟨notin,d⟩ := List.nodup_cons.mp no
    rw [cons_total, ih d]
    unfold mark
    simp only [List.mem_cons]
    split <;> split <;> split <;> grind

def mass (vs : List V) (b : Piece E) (i : V) := total vs (fun x => mark (b.proj x) i)

theorem group_sum (vs : List V) (b : Piece E) (f : V → Rat) :
    total vs (fun x => f (b.proj x)) = total b.ports (fun i => mass vs b i * f i) := by
  have q : total vs (fun x => f (b.proj x)) =
      total vs (fun x => total b.ports (fun i => mark (b.proj x) i * f i)) := by
    apply sum_congr
    intro x _
    rw [mark_sum b.ports b.distinct (b.proj x) f,ite_eq_left (b.port x)]
  rw [q,sum_swap vs b.ports (fun x i => mark (b.proj x) i * f i)]
  apply sum_congr
  intro i _
  unfold mass
  rw [Rat.mul_comm,← total_scalar]
  apply sum_congr
  intro x _
  rw [Rat.mul_comm]

omit [DecidableEq V] in
theorem twice_pairs (xs : List V) (f : V → V → Rat)
    (diag : ∀ i, f i i = 0) (sym : ∀ i j, f i j = f j i) :
    total xs (fun i => total xs (f i)) = 2*pairs f xs := by
  rw [double_sum xs f diag]
  have eq : (fun i j => f i j + f j i) = (fun i j => 2*f i j) := by
    funext i j
    rw [sym j i]
    grind
  rw [eq,pairs_scalar xs 2 f]

def routed (vs : List V) (b : Piece E) :=
  pairs (fun i j => mass vs b i * mass vs b j * W H i j) b.ports

/-- Exact unordered-pair multiplicity for a segment. The only enumeration
    requirement here is that the ports are listed without repetition. -/
theorem count_routed (hit : Solves E H) (vs : List V) (b : Piece E) :
    pairs (fun x y => W H (b.proj x) (b.proj y)) vs = routed H vs b := by
  let f := fun x y => W H (b.proj x) (b.proj y)
  let g := fun i j => mass vs b i * mass vs b j * W H i j
  have a := twice_pairs vs f (fun i => Wdiag H hit _) (fun i j => Wsym H _ _)
  have c := twice_pairs b.ports g (by intro i; unfold g; rw [Wdiag H hit]; grind)
    (by intro i j; unfold g; rw [Wsym H j i]; grind)
  have e : total vs (fun x => total vs (f x)) =
      total b.ports (fun i => total b.ports (g i)) := by
    unfold f
    rw [group_sum vs b (fun i => total vs (fun y => W H i (b.proj y)))]
    apply sum_congr
    intro i _
    rw [group_sum vs b (W H i),← total_scalar]
    apply sum_congr
    intro j _
    unfold g
    grind
  change pairs f vs = pairs g b.ports
  grind

omit [DecidableEq V] in
theorem pairs_swap (xs : List A) (ys : List B) (f : B → A → A → Rat) :
    pairs (fun i j => total ys (fun b => f b i j)) xs =
      total ys (fun b => pairs (f b) xs) := by
  induction xs with
  | nil => change 0 = total ys (fun _ => 0); rw [sum_zero]
  | cons x xs ih =>
    simp only [pairs,ih]
    rw [sum_swap xs ys (fun j b => f b x j)]
    rw [total_add ys (fun b => total xs (f b x)) (fun b => pairs (f b) xs)]

theorem global_bound (hit : Solves E H) (con : Connected E)
    {bs : List (Piece E)} (cov : Covers bs) (vs : List V) :
    pairs (W H) vs ≤ total bs (routed H vs) := by
  have h := pairs_mono vs (max_sum H hit con cov)
  rw [pairs_swap vs bs (fun b i j => W H (b.proj i) (b.proj j))] at h
  have q := sum_congr bs (f := fun b => pairs (fun i j => W H (b.proj i) (b.proj j)) vs)
    (g := routed H vs) (fun b _ => count_routed H hit vs b)
  rw [q] at h
  exact h

#print axioms Lollipop.Assembly.segment_sum
#print axioms Lollipop.Assembly.global_bound
end Lollipop.Assembly
