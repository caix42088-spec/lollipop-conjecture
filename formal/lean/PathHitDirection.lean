/-
  Directional identities and a sufficient condition for the fixed
  orientations to attain the pairwise maxima.
-/
import PathHitRank
namespace Lollipop.Graph.PathHit
open Local
set_option maxHeartbeats 2400000

theorem chain_advantage {c t x y : Rat} (lt : x < y) :
    chainTime c t x y - chainTime c t y x = (y-x)*(c-2*t+2*x+2*y) := by
  unfold chainTime
  rw [ite_eq_left (show x ≤ y by grind), ite_eq_right (show ¬ y ≤ x by grind)]
  grind

theorem height_separation {p i j : Nat} (hp : 2 ≤ p) (lt : i < j) (hj : p ≤ j) :
    height p i + 1 ≤ height p j := by
  have hr := root_next hp
  by_cases h : root p ≤ i
  · have a := height_mono hp (show i+1 ≤ j by omega)
    rw [height_succ h] at a
    exact a
  · have a := height_mono hp hj
    have b := height_succ (Nat.le_refl (root p))
    rw [root_next hp, height_core (root_lt hp)] at b
    rw [height_core (show i < p by omega)]
    rw [b] at a
    exact a

theorem core_identity {n p i j : Nat} (del : Bool) (hi : i < p) (hj : j < p) :
    time n p del i j = coreTime n p del j i := by
  unfold time
  rw [base_core hi, base_core hj, height_core hi, height_core hj]
  unfold chainTime
  split <;> grind

theorem tail_advantage {n p i j : Nat} (del : Bool)
    (hp : 2 ≤ p) (lt : i < j) (hj : p ≤ j) :
    time n p del i j - time n p del j i =
    time n p del (base p i) (root p) - time n p del (root p) (base p i) +
    (height p j - height p i) *
      (coreMass p del - 2 * tail n p + 2 * height p i + 2 * height p j) := by
  have hbi : base p i < p := by unfold base root; omega
  have sep := height_separation hp lt hj
  have adv := chain_advantage (c := coreMass p del) (t := tail n p)
    (show height p i < height p j by grind)
  rw [core_identity del hbi (root_lt hp), core_identity del (root_lt hp) hbi]
  unfold time
  rw [base_chain (show root p ≤ j by unfold root; omega)]
  grind

def bridgeMargin (n p : Nat) (del : Bool) :=
  coreMass p del - 2 * tail n p + 2

structure Directions (n p : Nat) (del : Bool) : Prop where
  ordinary : ZU n p del ≤ UZ n p del
  rootOrdinary : UR n p del ≤ RU n p del
  endpoints : ZR n p del ≤ RZ n p del
  margin : 0 ≤ bridgeMargin n p del
  ordinaryCap : RU n p del - UR n p del ≤ scale p del * bridgeMargin n p del
  endpointCap : RZ n p del - ZR n p del ≤ scale p del * bridgeMargin n p del

theorem core_order {n p i j : Nat} {del : Bool}
    (hp : 2 ≤ p) (hd : del = true → 4 ≤ p) (dir : Directions n p del)
    (lt : i < j) (hj : j < p) : time n p del i j ≤ time n p del j i := by
  apply Rat.le_of_mul_le_mul_left _ (scale_pos hp hd)
  change scaled n p del i j ≤ scaled n p del j i
  by_cases r : j = root p
  · subst j
    obtain ⟨a,b⟩ := root_roles (n := n) hp hd lt
    rw [a,b]
    split
    · exact dir.endpoints
    · exact dir.rootOrdinary
  · obtain ⟨a,b⟩ := below_roles (n := n) hp hd lt (show j < root p by unfold root at *; omega)
    rw [a,b]
    split
    · exact dir.ordinary
    · grind

theorem root_cap {n p : Nat} {del : Bool}
    (hp : 2 ≤ p) (hd : del = true → 4 ≤ p) (dir : Directions n p del)
    (i : Nat) (hi : i ≤ root p) :
    time n p del (root p) i - time n p del i (root p) ≤ bridgeMargin n p del := by
  by_cases e : i = root p
  · subst i
    rw [Rat.sub_self]
    exact dir.margin
  · obtain ⟨a,b⟩ := root_roles (n := n) hp hd (show i < root p by omega)
    apply Rat.le_of_mul_le_mul_left _ (scale_pos hp hd)
    have eq : scale p del * (time n p del (root p) i - time n p del i (root p)) =
        scaled n p del (root p) i - scaled n p del i (root p) := by unfold scaled; grind
    rw [eq,a,b]
    split
    · exact dir.endpointCap
    · exact dir.ordinaryCap

theorem tail_order {n p i j : Nat} {del : Bool}
    (hp : 2 ≤ p) (hd : del = true → 4 ≤ p) (dir : Directions n p del)
    (lt : i < j) (hj : p ≤ j) :
    time n p del j i ≤ time n p del i j := by
  have cap := root_cap hp hd dir (base p i) (by unfold base; omega)
  have margin := dir.margin
  have sep := height_separation hp lt hj
  have nn : 0 ≤ height p i := by
    have := le_cast (show base p i ≤ i by unfold base; omega)
    unfold height
    grind
  have m : bridgeMargin n p del ≤
      coreMass p del - 2 * tail n p + 2 * height p i + 2 * height p j := by
    unfold bridgeMargin
    grind
  have a := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ height p j - height p i by grind)
  have b := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ height p j - height p i by grind) margin
  have h := tail_advantage (n := n) del hp lt hj
  grind

theorem pairs_congr_range {n : Nat} {f g : Nat → Nat → Rat}
    (eq : ∀ i j, i < j → j < n → f i j = g i j) :
    pairs f (List.range n) = pairs g (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs_range, pairs_range, ih (fun i j hij hj => eq i j hij (by omega))]
    exact congrArg _ (range_congr (f := fun i => f i n) (g := fun i => g i n)
      (fun i hi => eq i n hi (by omega)))

theorem exact_outward {n p : Nat} {del : Bool}
    (hp : 2 ≤ p) (hd : del = true → 4 ≤ p) (dir : Directions n p del) :
    score n p del = outward n p del := by
  apply pairs_congr_range
  intro i j lt _
  unfold Census.cost directed
  rw [Rat.max_def]
  by_cases h : j < p
  · have := core_order hp hd dir lt h
    split <;> grind
  · have := tail_order hp hd dir lt (by omega)
    split <;> grind

#print axioms tail_advantage
#print axioms exact_outward
end Lollipop.Graph.PathHit

