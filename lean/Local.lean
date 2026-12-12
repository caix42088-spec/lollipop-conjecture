/-
  Merging branches and counting local contributions. The list in local_bound
  is the vertex list of a block. W is a symmetric segment cost with zero
  diagonal. Its total, row and entry bounds are separate hypotheses.
-/
import Init
namespace Lollipop.Local
set_option maxHeartbeats 4000000

/-- The polynomial 6 Q_j for a total of N+1 vertices. -/
def Q6 (N j : Rat) := -3*j^4+4*N*j^3+3*(N+1)*j^2-N*j

theorem Qstep (N j : Rat) :
    Q6 N j - Q6 N (j-1) = 6*(2*j-1)*j*(N+1-j) := by
  unfold Q6
  grind

theorem merge_identity (a b c : Rat) :
    Q6 (a+b+c) (a+b) - Q6 (a+b+c) a - Q6 (a+b+c) b =
      6*a*b*(2*c*(a+b)+a*b+(a+b+c+1)) := by
  unfold Q6
  grind

/-- Sort the three positive parts by putting the largest last. Symmetry
    of T identifies its difference with that for any permutation. -/
theorem merge_cap {N a b c T₁ T₂ T₃ : Rat}
    (hn : 10 ≤ N) (eq : a+b+c=N) (ha : 0 < a) (hb : 0 < b)
    (h1 : a ≤ c) (h2 : b ≤ c)
    (qa : 6*T₁=Q6 N a) (qb : 6*T₂=Q6 N b)
    (qc : 6*T₃ ≤ Q6 N (a+b)) :
    T₃-T₁-T₂ < 2*N*a*b*c := by
  have ss := Rat.mul_nonneg (show 0 ≤ N-10 by grind) (show 0 ≤ N+1 by grind)
  have cc := Rat.mul_nonneg (show 0 ≤ 3*c-N by grind) (show 0 ≤ 3*c+N by grind)
  have ac := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ b by grind)
  have bc := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by grind)
  have margin : 0 < 2*c^2-a*b-(N+1) := by grind
  have pos := Rat.mul_pos (Rat.mul_pos ha hb) margin
  have formula := merge_identity a b c
  rw [← eq] at qa qb qc pos ⊢
  grind

variable {α : Type}
def total (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum
def pairs (w : α → α → Rat) : List α → Rat
  | [] => 0
  | a::xs => total xs (w a) + pairs w xs

theorem cons_total (x : α) (xs : List α) (f : α → Rat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_add (xs : List α) (f g : α → Rat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [cons_total,ih]; grind

theorem total_scalar (xs : List α) (k : Rat) (f : α → Rat) :
    total xs (fun i => k*f i) = k*total xs f := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [cons_total,ih]; grind

theorem total_mono (xs : List α) {f g : α → Rat}
    (h : ∀ x, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [cons_total]; have := h x; grind

theorem pairs_mono (xs : List α) {f g : α → α → Rat}
    (h : ∀ i j, f i j ≤ g i j) : pairs f xs ≤ pairs g xs := by
  induction xs with
  | nil => simp [pairs] <;> grind
  | cons x xs ih =>
    simp only [pairs]
    have := total_mono xs (h x)
    grind

theorem pairs_add (xs : List α) (f g : α → α → Rat) :
    pairs (fun i j => f i j + g i j) xs = pairs f xs + pairs g xs := by
  induction xs with
  | nil => simp [pairs] <;> grind
  | cons x xs ih =>
    simp only [pairs,ih]
    rw [total_add xs (f x) (g x)]
    grind

theorem pairs_scalar (xs : List α) (k : Rat) (w : α → α → Rat) :
    pairs (fun i j => k*w i j) xs = k*pairs w xs := by
  induction xs with
  | nil => simp [pairs] <;> grind
  | cons x xs ih =>
    simp only [pairs,ih]
    rw [total_scalar xs k (w x)]
    grind

theorem double_sum (xs : List α) (w : α → α → Rat) (diag : ∀ i, w i i=0) :
    total xs (fun i => total xs (w i)) =
      pairs (fun i j => w i j + w j i) xs := by
  induction xs with
  | nil => simp [total,pairs]
  | cons x xs ih =>
    simp only [cons_total,diag,pairs]
    rw [total_add xs (fun i => w i x) (fun i => total xs (w i))]
    rw [total_add xs (w x) (fun i => w i x)]
    grind

/-- The linear term is bounded by the maximum row sum times the total mass. -/
theorem rows (xs : List α) (w : α → α → Rat) (z : α → Rat)
    (diag : ∀ i, w i i=0) (sym : ∀ i j, w i j=w j i)
    (hz : ∀ i, 0 ≤ z i) {D : Rat} (hD : ∀ i, total xs (w i) ≤ D) :
    pairs (fun i j => (z i + z j)*w i j) xs ≤ D*total xs z := by
  let f := fun i j => z i * w i j
  have d : ∀ i, f i i=0 := by intro i; simp [f,diag]
  have eq : (fun i j => (z i + z j)*w i j) =
      (fun i j => f i j + f j i) := by
    funext i j
    unfold f
    rw [sym j i]
    grind
  rw [eq,← double_sum xs f d,← total_scalar]
  apply total_mono
  intro i
  change total xs (fun j => z i*w i j) ≤ D*z i
  rw [total_scalar xs (z i) (w i)]
  have := Rat.mul_le_mul_of_nonneg_left (hD i) (hz i)
  grind

/-- Apply this to W(i,j) = max(H(i,j), H(j,i)), with
    P = 2m K - dk, D = 2m D_Bound - dd, M = 2m M_Bound.
    Taking dk, dd from the elementary or refined deductions gives (5),(6). -/
theorem local_bound (xs : List α) (w : α → α → Rat) (z : α → Rat)
    (diag : ∀ i, w i i=0) (sym : ∀ i j, w i j=w j i)
    (hz : ∀ i, 0 ≤ z i) {P D M : Rat}
    (hp : pairs w xs ≤ P) (hd : ∀ i, total xs (w i) ≤ D)
    (hm : ∀ i j, w i j ≤ M) :
    pairs (fun i j => (1+z i)*(1+z j)*w i j) xs ≤
      P + D*total xs z + M*pairs (fun i j => z i*z j) xs := by
  let linear := fun i j => (z i + z j)*w i j
  let cross := fun i j => z i*z j
  have h := rows xs w z diag sym hz hd
  have term : ∀ i j, (1+z i)*(1+z j)*w i j ≤
      w i j + linear i j + M*cross i j := by
    intro i j
    have := Rat.mul_le_mul_of_nonneg_left (hm i j) (Rat.mul_nonneg (hz i) (hz j))
    unfold linear cross
    grind
  have tr := pairs_mono xs term
  rw [pairs_add xs (fun i j => w i j + linear i j) (fun i j => M*cross i j),
      pairs_add xs w linear, pairs_scalar xs M cross] at tr
  change pairs linear xs ≤ D*total xs z at h
  change _ ≤ P + D*total xs z + M*pairs cross xs
  grind

#print axioms Lollipop.Local.Qstep
#print axioms Lollipop.Local.merge_cap
#print axioms Lollipop.Local.double_sum
#print axioms Lollipop.Local.local_bound

end Lollipop.Local
