/-
  Thus the integer ranking scores are actual graph scores throughout the
  comparison band. Outside the band the same theorem applies when its
  explicit orientation inequalities hold.
-/
import PathHitDirection
namespace Lollipop.Graph.PathHit
set_option maxHeartbeats 3000000

theorem L_directions {n p : Nat} (hp : 2 ≤ p) (hn : p ≤ n)
    (ineq : 4 * tail n p ≤ (p : Rat) * ((p : Rat)*(p-1)-2*tail n p+2)) :
    Directions n p false := by
  have nt : 0 ≤ tail n p := by unfold tail; have := le_cast hn; grind
  have pp : 0 < (p : Rat) := Rat.natCast_pos.mpr (by omega)
  have margin : 0 ≤ (p : Rat)*(p-1)-2*tail n p+2 := by
    apply Rat.le_of_mul_le_mul_left _ pp
    grind
  constructor <;>
    simp only [UZ,ZU,RZ,ZR,RU,UR,UU,scale,factor,mass,bridgeMargin,coreMass,defect,
      Bool.false_eq_true,↓reduceIte] <;> grind

theorem D_directions {n p : Nat} (hp : 4 ≤ p) (hn : p ≤ n)
    (first : (p : Rat)*(p-2) ≤ (4*tail n p-3)*(p-2)+2*tail n p)
    (second : 4*tail n p ≤ ((p : Rat)-2)*((p : Rat)*(p-1)-2*tail n p)) :
    Directions n p true := by
  have nt : 0 ≤ tail n p := by unfold tail; have := le_cast hn; grind
  have pp := le_cast hp
  have pp' : (4 : Rat) ≤ (p : Rat) := by grind
  have s := Network.square (p : Rat)
  have pos : 0 < (p : Rat)-2 := by grind
  have margin : 0 ≤ (p : Rat)*(p-1)-2*tail n p := by
    apply Rat.le_of_mul_le_mul_left _ pos
    grind
  have cap := Rat.mul_le_mul_of_nonneg_left second (show 0 ≤ (p : Rat) by grind)
  have more := Rat.mul_nonneg (show 0 ≤ (p : Rat)-2 by grind)
    (show 0 ≤ (p : Rat)+3 by grind)
  constructor <;>
    simp only [UZ,ZU,RZ,ZR,RU,UR,UU,scale,factor,mass,bridgeMargin,coreMass,defect,
      ↓reduceIte] <;> grind

/-- Equation (3), attached to the full graph definition of HT. -/
theorem L_exact {n p : Nat} (hp : 2 ≤ p) (hn : p ≤ n)
    (ineq : 4 * ((n : Int)-p) ≤ (p : Int) * (p*(p-1)-2*((n : Int)-p)+2))
    (g : Census.Valid (model n p false) (List.finRange n)) :
    Census.HT g = Rank.value n (.L p) := by
  have h := Rat.intCast_le_intCast.mpr ineq
  simp only [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_ofNat] at h
  have dir := L_directions (n := n) hp hn h
  rw [HT_formula hp hn (by simp) g, exact_outward hp (by simp) dir, outward_L hp hn]

/-- Equation (I), attached to the full graph definition of HT. -/
theorem D_exact {n p : Nat} (hp : 4 ≤ p) (hn : p ≤ n)
    (first : (p : Int)*(p-2) ≤ (4*((n : Int)-p)-3)*(p-2)+2*((n : Int)-p))
    (second : 4*((n : Int)-p) ≤ ((p : Int)-2)*(p*(p-1)-2*((n : Int)-p)))
    (g : Census.Valid (model n p true) (List.finRange n)) :
    Census.HT g = Rank.value n (.D p) := by
  have h := Rat.intCast_le_intCast.mpr first
  have k := Rat.intCast_le_intCast.mpr second
  simp only [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_ofNat] at h k
  have dir := D_directions (n := n) hp hn h k
  rw [HT_formula (by omega) hn (fun _ => hp) g,
    exact_outward (by omega) (fun _ => hp) dir, outward_D hp hn]

theorem L_band {n p : Nat} (hn : 145 ≤ n) (band : Rank.Band n p)
    (g : Census.Valid (model n p false) (List.finRange n)) :
    Census.HT g = Rank.value n (.L p) := by
  have dir := Rank.directions (n := n) (p := p) (by omega) band
  unfold Rank.Band at band
  exact L_exact (by omega) (by omega) dir.1 g

theorem D_band {n p : Nat} (hn : 145 ≤ n) (band : Rank.Band n p)
    (g : Census.Valid (model n p true) (List.finRange n)) :
    Census.HT g = Rank.value n (.D p) := by
  have dir := Rank.directions (n := n) (p := p) (by omega) band
  unfold Rank.Band at band
  exact D_exact (by omega) (by omega) dir.2.1 dir.2.2.1 g

#print axioms L_exact
#print axioms D_exact
#print axioms L_band
#print axioms D_band
end Lollipop.Graph.PathHit

