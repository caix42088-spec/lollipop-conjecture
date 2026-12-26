import DropDual
import RecLower
import RecDrop
namespace Lollipop.RecSpec.Drop
open Network Assembly Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E F : List (Edge V)} {b : Piece E} {v r : V}

theorem lower (c : Connected E) (simple : Simple E) {xs : List V}
    (nd : xs.Nodup) (sub : xs ⊆ b.ports)
    {h d : Rat} (len : (b.ports.length:Rat)=h) (ld : (xs.length:Rat)=d) :
    2*d*(d-1) ≤ h*total xs (fun i => total xs (resistance c i)) := by
  have l : total xs (fun _ => 2*(d-1)) ≤ total xs (fun i => h*total xs (resistance c i)) := by
    apply sum_le_on
    intro i hi
    have q : total xs (fun _ => 2) - 2*total xs (mark i) ≤ h*total xs (resistance c i) := by
      rw [← total_scalar,← total_scalar,← sum_sub]
      apply sum_le_on
      intro j hj
      by_cases n : i=j
      · subst j;rw [resistance_diagonal,mark];grind
      have u := resistance_lower c simple (sub hi) (sub hj) n
      rw [len] at u
      rw [mark,ite_eq_right n]
      grind
    rw [sum_constant,mark_total xs nd,ite_eq_left hi,ld] at q
    grind
  rw [sum_constant,ld,total_scalar _ h (fun i => total xs (resistance c i))] at l
  grind

theorem rayleigh (c : Connected E) (simple : Simple E) (hv : v ∈ b.ports) (hr : r ∈ W b v)
    (f : Connected (left b v r)) {i j : V} (hi : i ∈ (J b v hr).ports) (hj : j ∈ (J b v hr).ports) :
    resistance c i j ≤ resistance f i j := by
  let φ := voltage c i j
  let ψ x := φ ((J b v hr).proj x)
  have t := energy simple hv hr φ (voltage_fixed c (b:=b) (List.erase_subset hi) (List.erase_subset hj))
  have p := dual (left b v r) (voltage f i j) ψ 1
  have q : total (left b v r) (test (voltage f i j) ψ) = resistance c i j := by
    rw [show total _ _ = ψ i - ψ j from voltage_current f i j ψ]
    unfold ψ φ
    rw [(J b v hr).fixes _ hi,(J b v hr).fixes _ hj,voltage_zero]
    unfold resistance;grind
  have e : total E (test φ φ) = resistance c i j := by
    rw [show total _ _ = φ i - φ j from voltage_current c i j φ]
    unfold φ resistance;rw [voltage_zero];grind
  have a : total (left b v r) (test (voltage f i j) (voltage f i j)) = resistance f i j := by
    rw [show total _ _ = voltage f i j i - voltage f i j j from voltage_current f i j _]
    unfold resistance;rw [voltage_zero];grind
  have z := (sum_ge (W b v) (fun i => (φ v-φ i)^2) (fun _ _ => square _)).1
  change total (left b v r) (test ψ ψ) + _ = _ at t
  grind

private theorem calc_bound {h d X Y P Q R S : Rat}
    (hp : 0<h) (dp : 0<d) (e : P+Q=R)
    (x : 2*d*X ≤ d*d*P+d*S-1/2*Y) (y : 2*d*d*(R-0)-2*d*X ≤ d*d*Q+d)
    (l : 2*d*(d-1) ≤ h*Y) :
    d*h*R ≤ h-d+1+h*S := by
  have t : d*d*R ≤ d*S+d-1/2*Y := by rw [← e] at y ⊢;grind
  have a := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt hp)
  apply Rat.le_of_mul_le_mul_left _ dp
  grind

theorem increase (c : Connected E) (simple : Simple E) (hv : v ∈ b.ports) (hr : r ∈ W b v)
    (f : Connected (left b v r)) {h d : Rat} (len : ((J b v hr).ports.length:Rat)=h)
    (ld : ((W b v).length:Rat)=d) (hp : 0<h) (dp : 0<d)
    {j : V} (hj : j ∈ (J b v hr).ports) :
    d*h*resistance c v j ≤ h-d+1+h*total (W b v) (fun i => resistance f i j) := by
  let φ := voltage c v j
  let ψ x := φ ((J b v hr).proj x)
  have e := energy simple hv hr φ (voltage_fixed c (b:=b) hv (List.erase_subset hj))
  have a := average f (W b v) j ψ ld
  have t : total (W b v) (fun i => ψ i-ψ j) = total (W b v) (fun i => φ i-φ j) := by
    apply sum_congr
    intro i hi
    unfold ψ
    rw [(J b v hr).fixes _ (subW hi),(J b v hr).fixes _ hj]
  rw [t] at a
  have p : total E (test φ φ) = resistance c v j := by
    rw [show total _ _ = φ v - φ j from voltage_current c v j φ]
    unfold φ resistance;rw [voltage_zero];grind
  change total _ (test ψ ψ) + _ = _ at e
  rw [p] at e
  have y := star_dual (W b v) φ v j ld
  rw [show φ j=0 from voltage_zero c v j] at y a
  exact calc_bound hp dp e a y (lower (b:=J b v hr) (xs:=W b v) f (smaller simple _ _ _)
    (b.distinct.sublist List.filter_sublist) subW len ld)

end Lollipop.RecSpec.Drop
