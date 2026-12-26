/-
  A replacement for the spectral estimate in the middle range of (15).
  Clip the voltage between two selected high-degree ports and subtract
  its mean. The cut at zero bounds the sum of its positive parts.
  The cuts at the extreme levels bound the two selected values.
-/
import AssemblyFoster
namespace Lollipop.Assembly.Clip
open Network Local
set_option maxHeartbeats 3000000
variable {V : Type} {E : List (Edge V)} {b : Piece E}
variable {φ z : V → Rat}

def pos (x : Rat) : Rat := if 0 < x then x else 0
def flag (z : V → Rat) (c : Rat) (x : V) : Rat := if c ≤ z x then 1 else 0
def charge (z : V → Rat) (c : Rat) (i j : V) :=
  (z i - z j) * (flag z c i - flag z c j)

def Shorter (φ z : V → Rat) := ∀ i j, z j < z i → z i-z j ≤ φ i-φ j

theorem pos_nn (a : Rat) : 0 ≤ pos a := by unfold pos; split <;> grind
theorem pos_ge (a : Rat) : a ≤ pos a := by unfold pos; split <;> grind
theorem charge_sym (z : V → Rat) (c : Rat) (x y : V) :
    charge z c x y = charge z c y x := by unfold charge; grind
theorem charge_nn (z : V → Rat) (c : Rat) (x y : V) : 0 ≤ charge z c x y := by
  unfold charge flag
  split <;> split <;> grind

theorem full_cut (xs : List V) (z : V → Rat) (center : total xs z = 0) :
    pairs (charge z 0) xs = (xs.length : Rat) * total xs (fun i => pos (z i)) := by
  let w := fun i j => flag z 0 i * (z i-z j)
  have diag : ∀ i, w i i = 0 := by intro i; unfold w; grind
  have eq : charge z 0 = fun i j => w i j + w j i := by
    funext i j; unfold charge w; grind
  rw [eq, ← double_sum xs w diag, ← total_scalar]
  apply sum_congr
  intro i _
  unfold w
  rw [total_scalar xs _ (fun j => z i - z j), sum_sub xs (fun _ => z i) z,
    sum_constant, center]
  unfold pos flag
  split <;> split <;> grind

theorem reverse_center (xs : List V) (center : total xs z = 0) :
    total xs (fun i => pos (-z i)) = total xs (fun i => pos (z i)) := by
  have id : (fun i => pos (-z i)) = (fun i => pos (z i)-z i) := by
    funext i; unfold pos; split <;> split <;> grind
  rw [id,sum_sub xs (fun i => pos (z i)) z, center]
  grind

theorem reverse_shorter (x : V) (h : Shorter φ z) :
    Shorter (reversed φ x) (fun i => -z i) := by
  intro i j lt
  have := h j i (by grind)
  unfold reversed
  grind

variable [DecidableEq V]

def bill (b : Piece E) (w : V → V → Rat) (e : Edge V) :=
  keeps b e * w (b.proj e.1) (b.proj e.2)

theorem bill_cap (simple : Simple E) (b : Piece E) (w : V → V → Rat)
    (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j) :
    total E (bill b w) ≤ pairs w b.ports := by
  unfold bill
  rw [weighted_edges b w sym]
  apply pair_le_off _ b.distinct
  intro i hi j hj ne
  have := Rat.mul_le_mul_of_nonneg_right (projected_simple simple b ne) (nn i j)
  grind

theorem cut_current {x y : V} (f : UnitCurrent E x y φ) (b : Piece E)
    (h : Shorter φ z) (c : Rat) : total E (bill b (charge z c)) ≤ 1 := by
  let g := fun i => flag z c (b.proj i)
  have bound : total E (bill b (charge z c)) ≤ total E (test φ g) := by
    apply sum_le_on
    intro e he
    rcases b.retract e he with q|⟨l,r⟩
    · unfold bill charge test g
      rw [q]
      grind
    · have a := h e.1 e.2
      have d := h e.2 e.1
      unfold bill keeps charge test g flag
      rw [l,r]
      split <;> split <;> split <;> grind
  have eq : total E (test φ g) = g x - g y := f g
  rw [eq] at bound
  unfold g flag at bound
  split at bound <;> split at bound <;> grind

theorem mean_bound {x y : V} (f : UnitCurrent E x y φ) (simple : Simple E)
    (b : Piece E) (h : Shorter φ z) (center : total b.ports z = 0)
    {D : Rat} (span : ∀ i j, z i - z j ≤ D) :
    (b.ports.length : Rat) * total b.ports (fun i => pos (z i)) ≤
    1 + (choose (width b) - rank b)*D := by
  have nn : ∀ i j, 0 ≤ D - charge z 0 i j := by
    intro i j
    have a := span i j
    have c := span j i
    unfold charge flag
    split <;> split <;> grind
  have sym : ∀ i j, D-charge z 0 i j = D-charge z 0 j i := by
    intro i j; rw [charge_sym z 0 i j]
  have cap := bill_cap simple b (fun i j => D-charge z 0 i j) sym nn
  have eq : bill b (fun i j => D-charge z 0 i j) =
      (fun e => D*keeps b e - bill b (charge z 0) e) := by
    funext e; unfold bill; grind
  rw [eq,sum_sub E (fun e => D*keeps b e) (bill b (charge z 0)),
    total_scalar E _ (keeps b),pair_sub b.ports (fun _ _ => D) (charge z 0),
    full_cut b.ports z center] at cap
  have cnt := pair_constant b.ports D
  have budget := cut_current f b h 0
  unfold choose rank width edgeCount
  grind

def debit (u : V) (z : V → Rat) (i j : V) :=
  if i = u ∧ i ≠ j then pos (z j) else 0

theorem debit_cap (simple : Simple E) (b : Piece E) (z : V → Rat) (u : V)
    (hu : u ∈ b.ports) :
    total E (bill b (fun i j => debit u z i j + debit u z j i)) ≤
    total b.ports (fun i => pos (z i)) := by
  have diag : ∀ i, debit u z i i = 0 := by simp [debit]
  have sym : ∀ i j, debit u z i j + debit u z j i = debit u z j i + debit u z i j :=
    fun _ _ => Rat.add_comm _ _
  have nn (i j : V) : 0 ≤ debit u z i j := by
    unfold debit; split
    · exact pos_nn _
    · grind
  have cap := bill_cap simple b (fun i j => debit u z i j + debit u z j i)
    sym (fun i j => Rat.add_nonneg (nn i j) (nn j i))
  rw [← double_sum b.ports _ diag] at cap
  apply Rat.le_trans cap
  have eq := mark_sum b.ports b.distinct u (fun _ => total b.ports (fun i => pos (z i)))
  rw [ite_eq_left hu] at eq
  rw [← eq]
  apply sum_le_on
  intro i hi
  rw [← total_scalar]
  apply sum_le_on
  intro j _
  have := pos_nn (z j)
  unfold mark debit
  split <;> split <;> grind

omit [DecidableEq V] in
theorem charge_peak {i j : V} {z : V → Rat} (_hi : z j ≤ z i) :
    z i ≤ charge z (z i) i j + pos (z j) := by
  have := pos_ge (z j)
  unfold charge flag
  split <;> split <;> grind

theorem peak_bound {x y : V} (f : UnitCurrent E x y φ) (simple : Simple E)
    (b : Piece E) (h : Shorter φ z) {u : V} (hu : u ∈ b.ports)
    (top : ∀ i, z i ≤ z u) :
    z u * internalDegree b u ≤ 1 + total b.ports (fun i => pos (z i)) := by
  let w := fun i j => debit u z i j + debit u z j i
  have edge (e : Edge V) : z u * incidentAt b u e ≤
      bill b (charge z (z u)) e + bill b w e := by
    let i := b.proj e.1
    let j := b.proj e.2
    change z u * (mark i u - mark j u)^2 ≤
      (if i = j then 0 else 1)*charge z (z u) i j + (if i = j then 0 else 1)*w i j
    by_cases eq : i = j
    · rw [eq]; simp <;> grind
    rw [ite_eq_right eq]
    by_cases a : i = u
    · have c := charge_peak (top j)
      have hju : j ≠ u := by grind
      unfold w debit mark
      rw [a]
      simp only [hju, Ne.symm hju,ne_eq,not_false_eq_true,and_self,↓reduceIte]
      grind
    by_cases d : j = u
    · have c := charge_peak (top i)
      unfold w debit mark
      rw [d,charge_sym z (z u) i u]
      simp only [a,Ne.symm a,ne_eq,not_false_eq_true,and_self,↓reduceIte]
      grind
    have c := charge_nn z (z u) i j
    simp [w,debit,mark,a,d]
    grind
  have sum := sum_le_on E (fun e _ => edge e)
  rw [total_scalar E (z u) (incidentAt b u),total_add E (bill b (charge z (z u))) (bill b w)] at sum
  have cap := cut_current f b h (z u)
  have d : total E (bill b w) ≤ total b.ports (fun i => pos (z i)) := debit_cap simple b z u hu
  change z u * total E (incidentAt b u) ≤ _
  grind

def clip (l r a : Rat) := if a < l then l else if r < a then r else a

theorem dense_difference {x y : V} (f : UnitCurrent E x y φ) (simple : Simple E)
    (b : Piece E) (big : 144 ≤ width b) (few : choose (width b) - rank b ≤ 6*width b)
    {u v : V} (hu : u ∈ b.ports) (hv : v ∈ b.ports)
    (du : width b ≤ 6 * internalDegree b u) (dv : width b ≤ 6 * internalDegree b v) :
    50 * (φ u - φ v) ≤ 9 := by
  by_cases ord : φ v ≤ φ u
  case neg => grind
  let D := φ u - φ v
  let w := fun i => clip (φ v) (φ u) (φ i)
  let p : Rat := b.ports.length
  let μ := total b.ports w / p
  let z := fun i => w i - μ
  have pn : 145 ≤ p := by unfold p; unfold width at big; grind
  have den : p ≠ 0 := by grind
  have center : total b.ports z = 0 := by
    unfold z
    rw [sum_sub b.ports w (fun _ => μ), sum_constant]
    have id : μ * p = total b.ports w := Rat.div_mul_cancel den
    change total b.ports w - p*μ = 0
    grind
  have short : Shorter φ z := by
    intro i j hi
    unfold z w clip at *
    grind
  have top : ∀ i, z i ≤ z u := by
    intro i
    unfold z w clip
    grind
  have bot : ∀ i, z v ≤ z i := by
    intro i
    unfold z w clip
    grind
  have diff : z u - z v = D := by
    unfold z w clip D
    grind
  have span : ∀ i j, z i - z j ≤ D := by
    intro i j
    have := top i
    have := bot j
    grind
  let P := total b.ports (fun i => pos (z i))
  have pn' : 0 ≤ P := (sum_ge b.ports _ (fun i _ => pos_nn (z i))).1
  have cap : p * P ≤ 1 + (choose (width b)-rank b)*D :=
    mean_bound f simple b short center span
  have upper : z u * internalDegree b u ≤ 1 + P := peak_bound f simple b short hu top
  have lower := peak_bound (opposite f) simple b (reverse_shorter x short) hv
    (fun i => by have := bot i; grind)
  rw [reverse_center b.ports center] at lower
  change -z v * internalDegree b v ≤ 1 + P at lower
  have first : 24*z u ≤ 1 + P := by
    by_cases h : 0 ≤ z u
    · have := Rat.mul_le_mul_of_nonneg_left (show 24 ≤ internalDegree b u by grind) h
      grind
    · grind
  have second : 24*(-z v) ≤ 1 + P := by
    by_cases h : 0 ≤ -z v
    · have := Rat.mul_le_mul_of_nonneg_left (show 24 ≤ internalDegree b v by grind) h
      grind
    · grind
  have dnn : 0 ≤ D := by unfold D; grind
  have ep : width b = p-1 := rfl
  have le : P ≤ 1/100 + 6*D := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < p by grind)
    have a := Rat.mul_le_mul_of_nonneg_right few dnn
    rw [ep] at a cap
    grind
  change 50*D ≤ 9
  grind

#print axioms mean_bound
#print axioms peak_bound
#print axioms dense_difference
end Lollipop.Assembly.Clip

