import Voltage
namespace Lollipop.Assembly.Variation
open Network Local
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}
variable {φ : V → Rat} {x y : V}
set_option maxHeartbeats 2500000

def dist (φ : V → Rat) (i j : V) := up (φ i-φ j)+up (φ j-φ i)

theorem half_row (f : UnitCurrent E x y φ) (a : Atom b) (big : 2 ≤ width b)
    {t z : V} (ht : t ∈ b.ports) (hz : z ∈ b.ports) :
    4*(φ z-φ t)-1 ≤ total b.ports (fun j => up (φ z-φ j)) := by
  obtain ⟨s⟩ := line_exists b φ a
  have w : width b=(s.h:Rat) := by rw [width,s.len];grind
  have l : 2 ≤ s.h := Rat.natCast_le_natCast.mp (by grind)
  have m := from_left s f (no_cut a) l z hz
  have r : level s 0 ≤ φ t := by
    have u := s.mono 0 (s.loc t) (by omega)
    rw [s.recover t ht] at u
    exact u
  grind

theorem lower (f : UnitCurrent E x y φ) (a : Atom b) (big : 2 ≤ width b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    ((b.ports.length:Rat)) * (4*(φ x-φ y)-2) ≤ 2*pairs (dist φ) b.ports := by
  have le (i : V) (hi : i ∈ b.ports) : 4*(φ x-φ y)-2 ≤ total b.ports (dist φ i) := by
    have l := half_row f a big hy hi
    have r := half_row (opposite f) a big hx hi
    unfold reversed at r
    have eq : (fun j => up (φ x-φ i-(φ x-φ j))) = (fun j => up (φ j-φ i)) := by
      funext j; congr 1;grind
    rw [eq] at r
    have e : total b.ports (dist φ i) =
        total b.ports (fun j => up (φ i-φ j)) + total b.ports (fun j => up (φ j-φ i)) :=
      total_add _ _ _
    grind
  have h := sum_le_on b.ports (f:=fun _ => 4*(φ x-φ y)-2) le
  have d (i : V) : dist φ i i = 0 := by
    unfold dist
    rw [up_neg (show φ i-φ i ≤ 0 by grind)];grind
  have e : (fun i j => dist φ i j + dist φ j i) = (fun i j => 2*dist φ i j) := by
    funext i j; unfold dist;grind
  rw [sum_constant,double_sum _ _ d,e,pairs_scalar _ _ (dist φ)] at h
  exact h

omit [DecidableEq V] in
theorem unit_cost (s : Line b φ) {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    dist φ i j ≤ 2*((φ i-φ j)*((s.loc i:Rat)-(s.loc j:Rat))) := by
  have ord {u v : V} (hu : u ∈ b.ports) (hv : v ∈ b.ports) (lt : s.loc u < s.loc v) :
      dist φ u v ≤ 2*((φ u-φ v)*((s.loc u:Rat)-(s.loc v:Rat))) := by
    have p := s.mono _ _ (Nat.le_of_lt lt)
    rw [s.recover _ hu,s.recover _ hv] at p
    have t := Rat.natCast_le_natCast.mpr lt
    have z := Rat.mul_nonneg (show 0 ≤ φ v-φ u by grind)
      (show 0 ≤ (s.loc v:Rat)-(s.loc u:Rat)-1 by grind)
    have cap := up_bound (show 0 ≤ φ v-φ u by grind)
    unfold dist
    rw [up_neg (show φ u-φ v ≤ 0 by grind)]
    grind
  rcases Nat.lt_trichotomy (s.loc i) (s.loc j) with h|h|h
  · exact ord hi hj h
  · have eq := (s.recover _ hi).symm.trans ((congrArg _ h).trans (s.recover _ hj))
    subst j;unfold dist;rw [up_neg (show φ i-φ i ≤ 0 by grind)];grind
  · have := ord hj hi h
    unfold dist at *
    grind

theorem edge_cost (f : UnitCurrent E x y φ) (a : Atom b) :
    total E (fun e => keeps b e * dist φ (b.proj e.1) (b.proj e.2)) ≤ 2*width b := by
  obtain ⟨s⟩ := line_exists b φ a
  let ψ := fun v => (s.loc (b.proj v):Rat)
  have le (e : Edge V) (he : e ∈ E) :
      keeps b e * dist φ (b.proj e.1) (b.proj e.2) ≤ 2*test φ ψ e := by
    unfold keeps
    split
    · next eq => unfold test ψ;rw [eq];grind
    · next ne =>
      obtain ⟨l,r⟩ := (b.retract e he).resolve_left ne
      unfold test ψ
      have k := unit_cost s (b.port e.1) (b.port e.2)
      rw [l,r] at k ⊢
      grind
  have e := sum_le_on E le
  have t : total E (test φ ψ) = ψ x-ψ y := f _
  rw [total_scalar _ _ (test φ ψ),t] at e
  have hi : ψ x ≤ (s.h:Rat) := Rat.natCast_le_natCast.mpr (s.limit _ (b.port x))
  have lo : 0 ≤ ψ y := Rat.natCast_nonneg
  rw [width,s.len];grind

theorem upper (f : UnitCurrent E x y φ) (a : Atom b) (simple : Simple E) :
    pairs (dist φ) b.ports ≤ choose (width b)-rank b+2*width b := by
  let w := fun i j => 1-dist φ i j
  have sym (i j : V) : w i j=w j i := by unfold w dist;grind
  have pos (i j : V) : 0 ≤ w i j := by
    unfold w dist
    by_cases h : φ i ≤ φ j
    · rw [up_neg (show φ i-φ j ≤ 0 by grind)]
      have := up_bound (show 0 ≤ φ j-φ i by grind)
      grind
    · rw [up_neg (show φ j-φ i ≤ 0 by grind)]
      have := up_bound (show 0 ≤ φ i-φ j by grind)
      grind
  have lo : pairs (fun i j => total E (link b i j)*w i j) b.ports ≤ pairs w b.ports := by
    apply pair_le_off _ b.distinct
    intro i hi j hj ne
    have := Rat.mul_le_mul_of_nonneg_right (projected_simple simple b ne) (pos i j)
    grind
  rw [← weighted_edges b w sym] at lo
  have eq : (fun e => keeps b e * w (b.proj e.1) (b.proj e.2)) =
      (fun e => keeps b e - keeps b e * dist φ (b.proj e.1) (b.proj e.2)) := by
    funext e;unfold w;grind
  rw [eq,sum_sub _ (keeps b) (fun e => keeps b e * dist φ (b.proj e.1) (b.proj e.2))] at lo
  unfold w at lo
  rw [pair_sub _ (fun _ _ => 1) (dist φ)] at lo
  have total1 := pair_constant b.ports 1
  have l := edge_cost f a
  unfold choose rank width edgeCount at *
  grind

/-- A voltage-only proof of the first bound in (11). -/
theorem chord (con : Connected E) (simple : Simple E) (a : Atom b) (big : 2 ≤ width b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    2*width b*resistance con x y ≤ 3*width b + (choose (width b)-rank b) := by
  have p := lower (voltage_current con x y) a big hx hy
  have q := upper (voltage_current con x y) a simple
  rw [voltage_zero] at p
  have e : (b.ports.length:Rat) = width b+1 := by unfold width;grind
  rw [e] at p
  unfold resistance
  by_cases m : 1 ≤ 2*voltage con x y x
  · grind
  · have k := Rat.mul_le_mul_of_nonneg_left (show 2*voltage con x y x ≤ 1 by grind)
      (show 0 ≤ width b by grind)
    have t := rank_cap simple b
    grind
#print axioms chord
end Lollipop.Assembly.Variation
