import AssemblyLarge
namespace Lollipop.Assembly
open Network Local Endpoints
variable {V : Type} [DecidableEq V] {E : List (Edge V)}
set_option maxHeartbeats 2200000

/-- A nonnegative all-pairs test with no endpoint correction suffices on a clique. -/
theorem complete_end (con : Connected E) (simple : Simple E) (b : Piece E) {x y : V}
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    missing b = 0 → (width b + 1)*resistance con x y ≤ 2 := by
  intro zero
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
  let w := fun i j => 2 * φ x -
      (liftPair (star φ x) i j - liftPair (star φ y) i j)
  have sym (i j : V) : w i j = w j i := by unfold w liftPair;grind
  have nn (i j : V) : 0 ≤ w i j := by
    have a := cap eq hn hp z i j
    have l : liftPair (spike x y) i j ≤ 1 := by
      unfold liftPair spike mark
      grind (splits := 12)
    have u := Rat.mul_le_mul_of_nonneg_left l (hn x)
    unfold w
    grind
  have h := Clip.bill_cap simple b w sym nn
  have lower : total E (fun e => 2 * φ x * keeps b e -
      (test φ (pin b x) e - test φ (pin b y) e)) ≤ total E (Clip.bill b w) := by
    apply sum_le_on
    intro e he
    rw [← edge_star b φ x e he, ← edge_star b φ y e he]
    unfold Clip.bill w
    unfold keeps
    split <;> grind
  rw [sum_sub _ (fun e => 2 * φ x * keeps b e) (fun e => test φ (pin b x) e - test φ (pin b y) e),
    total_scalar _ _ (keeps b),sum_sub E (test φ (pin b x)) (test φ (pin b y))] at lower
  have left (j : V) : total E (test φ (pin b j)) = pin b j x - pin b j y := f _
  rw [left,left] at lower
  simp only [pin,b.fixes _ hx,b.fixes _ hy,mark,eq,Ne.symm eq,↓reduceIte] at lower
  unfold w at h
  rw [pair_sub _ (fun i j => 2 * φ x)
      (fun i j => liftPair (star φ x) i j - liftPair (star φ y) i j),
    pair_sub _ (liftPair (star φ x)) (liftPair (star φ y)),
    total_star _ b.distinct φ x hx,total_star _ b.distinct φ y hy,z] at h
  have k := pair_constant b.ports (2 * φ x)
  change _ * φ x ≤ 2
  unfold w at lower
  unfold missing at zero
  have mul := congrArg (fun z : Rat => z * φ x) zero
  unfold rank width choose edgeCount at *
  grind
#print axioms complete_end
end Lollipop.Assembly
