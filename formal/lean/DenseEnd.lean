import AssemblyClip
/- Complement bound by testing directly on the two source pins. -/
namespace Lollipop.Assembly
open Network Local
variable {V : Type} [DecidableEq V] {E : List (Edge V)}
set_option maxHeartbeats 2500000
namespace Endpoints
def spike (x y i j : V) := mark x i * mark y j
def star (φ : V → Rat) (x i j : V) := mark x i * (φ i-φ j)
def liftPair (u : V → V → Rat) (i j : V) := u i j + u j i
theorem total_star (vs : List V) (nd : vs.Nodup) (φ : V → Rat) (x : V) (hx : x ∈ vs) :
    pairs (liftPair (star φ x)) vs = (vs.length:Rat)*φ x-total vs φ := by
  have d (i : V) : star φ x i i = 0 := by unfold star;grind
  unfold liftPair
  rw [← double_sum _ _ d]
  have q (i : V) : total vs (star φ x i) = mark x i*((vs.length:Rat)*φ i-total vs φ) := by
    unfold star
    rw [total_scalar vs _ (fun j => φ i-φ j),sum_sub _ (fun _ => φ i) φ,sum_constant]
  rw [sum_congr vs (fun i _ => q i),mark_sum _ nd x (fun i => (vs.length:Rat)*φ i-total vs φ),
    ite_eq_left hx]

theorem total_spike (vs : List V) (nd : vs.Nodup) {x y : V} (hx : x ∈ vs) (hy : y ∈ vs)
    (ne : x ≠ y) : pairs (liftPair (spike x y)) vs = 1 := by
  have d (i : V) : spike x y i i = 0 := by unfold spike mark;grind
  have s : total vs (mark y) = 1 := by
    have a := mark_sum vs nd y (fun _ => 1)
    simpa [hy,Rat.mul_one] using a
  unfold liftPair
  rw [← double_sum _ _ d]
  have q (i : V) : total vs (spike x y i) = mark x i*1 := by
    unfold spike
    rw [total_scalar vs _ (mark y),s]
  rw [sum_congr vs (fun i _ => q i),mark_sum _ nd x (fun _ => 1),ite_eq_left hx]

theorem edge_star (b : Piece E) (φ : V → Rat) (x : V) (e : Edge V) (he : e ∈ E) :
    Clip.bill b (liftPair (star φ x)) e = test φ (pin b x) e := by
  unfold Clip.bill liftPair star keeps test pin
  have sym (i : V) : mark x i = mark i x := by unfold mark;grind
  simp only [sym (b.proj e.1),sym (b.proj e.2)]
  rcases b.retract e he with h|⟨l,r⟩
  · rw [h];grind
  · rw [l,r];split <;> grind

theorem cap {x y : V} (ne : x ≠ y) {φ : V → Rat}
    (hn : ∀ i, 0 ≤ φ i) (hp : ∀ i, φ i ≤ φ x) (z : φ y=0) (i j : V) :
    0 ≤ φ x + φ x * liftPair (spike x y) i j -
      (liftPair (star φ x) i j - liftPair (star φ y) i j) := by
  have a := hn i
  have b := hn j
  have c := hp i
  have d := hp j
  unfold liftPair spike star mark
  by_cases xi : x = i <;> by_cases yi : y = i <;> by_cases xj : x = j <;> by_cases yj : y = j <;>
    (repeat first | split)
  all_goals grind
end Endpoints
open Endpoints

theorem dense_end (con : Connected E) (simple : Simple E) (b : Piece E) {x y : V}
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    (width b - (choose (width b)-rank b))*resistance con x y ≤ 2 := by
  by_cases eq : x=y
  · subst y
    unfold resistance
    rw [voltage_zero];grind
  let φ := voltage con x y
  have f : UnitCurrent E x y φ := voltage_current con x y
  have z : φ y = 0 := voltage_zero con x y
  have hn := nonnegative con f z
  have hp (i : V) : φ i ≤ φ x := by
    have h := nonnegative con (opposite f) (by unfold reversed;grind) i
    unfold reversed at h;grind
  let w := fun i j => φ x + φ x * liftPair (spike x y) i j -
      (liftPair (star φ x) i j - liftPair (star φ y) i j)
  have sym (i j : V) : w i j = w j i := by unfold w liftPair;grind
  have h := Clip.bill_cap simple b w sym (cap eq hn hp z)
  have lower : total E (fun e => φ x * keeps b e -
      (test φ (pin b x) e - test φ (pin b y) e)) ≤ total E (Clip.bill b w) := by
    apply sum_le_on
    intro e he
    rw [← edge_star b φ x e he, ← edge_star b φ y e he]
    have s : 0 ≤ liftPair (spike x y) (b.proj e.1) (b.proj e.2) := by
      unfold liftPair spike mark
      grind (splits := 12)
    have u := Rat.mul_nonneg (hn x) s
    unfold Clip.bill w
    unfold keeps
    split <;> grind
  rw [sum_sub _ (fun e => φ x * keeps b e) (fun e => test φ (pin b x) e - test φ (pin b y) e),
    total_scalar _ _ (keeps b),sum_sub E (test φ (pin b x)) (test φ (pin b y))] at lower
  have left (j : V) : total E (test φ (pin b j)) = pin b j x - pin b j y := f _
  rw [left,left] at lower
  simp only [pin,b.fixes _ hx,b.fixes _ hy,mark,eq,Ne.symm eq,↓reduceIte] at lower
  unfold w at h
  rw [pair_sub _ (fun i j => φ x + φ x*liftPair (spike x y) i j)
      (fun i j => liftPair (star φ x) i j - liftPair (star φ y) i j),
    pair_sub _ (liftPair (star φ x)) (liftPair (star φ y)),
    pairs_add _ (fun _ _ => φ x) (fun i j => φ x * liftPair (spike x y) i j),
    pairs_scalar _ _ (liftPair (spike x y)),total_spike _ b.distinct hx hy eq,
    total_star _ b.distinct φ x hx,total_star _ b.distinct φ y hy,z] at h
  have k := pair_constant b.ports (φ x)
  change _ * φ x ≤ 2
  unfold w at lower
  unfold rank width choose edgeCount at *
  grind
#print axioms dense_end
end Lollipop.Assembly
