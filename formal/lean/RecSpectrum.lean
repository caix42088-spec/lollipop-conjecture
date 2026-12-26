import RecSpec
import AssemblyLarge
import AssemblyMissing

/-!
  Complement energy estimates for every irreducible or reducible piece.
  For the voltage φ let w be its Laplacian on the complement. Cauchy on
  each complementary star gives ||w||² ≤ (p−gap) Q(φ), where Q is the
  complementary Dirichlet form. Applying Q to δₓ−δᵧ−gap φ then gives
  the entrywise estimate, including the correction for a missing edge.
-/
namespace Lollipop.Assembly
open Network Local Endpoints
set_option maxHeartbeats 4500000

namespace Complement
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}
    {x y i j : V} {d : Rat}

def μ (b : Piece E) (i j : V) : Rat :=
  if i=j then 0 else 1-total E (link b i j)

def deg (b : Piece E) (i : V) := total b.ports (μ b i)

def L (b : Piece E) (f : V → Rat) (i : V) :=
  total b.ports (fun j => μ b i j*(f i-f j))

def Q (b : Piece E) (f : V → Rat) :=
  pairs (fun i j => μ b i j*(f i-f j)^2) b.ports

theorem sym (b : Piece E) (i j : V) : μ b i j = μ b j i := by
  have e : link b i j=link b j i := by funext a; unfold link; grind
  unfold μ
  rw [e]
  grind

theorem diag (b : Piece E) (i : V) : μ b i i = 0 := by simp [μ]

theorem nn (simple : Simple E) (i j : V) : 0 ≤ μ b i j := by
  unfold μ
  split
  · exact Rat.le_refl
  next ne => have := projected_simple simple b ne; grind

theorem le_one (b : Piece E) (i j : V) : μ b i j ≤ 1 := by
  have h := (sum_ge E (link b i j) (by
    intro e _
    unfold link pin mark
    split <;> split <;> split <;> split <;> grind)).1
  unfold μ; split <;> grind

theorem deg_nonnegative (simple : Simple E) (b : Piece E) (i : V) : 0 ≤ deg b i :=
  (sum_ge b.ports _ (fun j _ => nn (b:=b) simple i j)).1

theorem star_eq (b : Piece E) (f : V → Rat) (i : V) (hi : i ∈ b.ports) :
    L b f i = (b.ports.length:Rat)*f i-total b.ports f-total E (test f (pin b i)) := by
  let w := liftPair (star f i)
  have ws : ∀ j k, w j k=w k j := by intro j k; unfold w liftPair; grind
  have h : total E (test f (pin b i)) = pairs (fun j k => total E (link b j k)*w j k) b.ports := by
    rw [← weighted_edges _ w ws]
    exact sum_congr _ (fun e he => (edge_star b f i e he).symm)
  have p : L b f i = pairs (fun j k => μ b j k*w j k) b.ports := by
    let a (j k : V) := mark i j * (μ b j k*(f j-f k))
    have d : ∀ j, a j j = 0 := by intro j; unfold a; grind
    have eq (j k : V) : μ b j k*w j k = a j k + a k j := by
      unfold w liftPair star a
      rw [sym b k j]; grind
    rw [pair_eq_on b.ports (fun j _ k _ => eq j k),← double_sum _ a d]
    have row (j : V) : total b.ports (a j) = mark i j*L b f j :=
      total_scalar b.ports _ _
    rw [sum_congr b.ports (fun j _ => row j),mark_sum _ b.distinct _ (L b f),ite_eq_left hi]
  rw [p,h,← total_star b.ports b.distinct f i hi]
  change _ = pairs w b.ports - _
  rw [← pair_sub]
  apply Forest.off_equal _ b.distinct
  intro j _ k _ ne
  rw [μ,ite_eq_right ne]
  grind

theorem degree (b : Piece E) (hi : i ∈ b.ports) :
    deg b i = width b-internalDegree b i := by
  have z := star_eq b (mark i) i hi
  rw [mark_total _ b.distinct i,ite_eq_left hi,show mark i i=1 by simp [mark]] at z
  have h : L b (mark i) i = deg b i := by
    apply sum_congr
    intro j _
    by_cases e : i=j
    · subst j; rw [diag]; grind
    · simp [mark,e]; grind
  have eq : total E (test (mark i) (pin b i))=internalDegree b i := by
    apply sum_congr
    intro e he
    rcases b.retract e he with a|⟨a,c⟩
    · unfold test pin
      rw [a]; grind
    · unfold test pin
      rw [a,c]
      have s (k : V) : mark i k = mark k i := by unfold mark; grind
      rw [s e.1,s e.2]; grind
  rw [h,eq] at z
  unfold width
  grind

theorem handshake (b : Piece E) : total b.ports (deg b)=2*missing b := by
  rw [sum_congr b.ports (fun i hi => degree b hi),
    sum_sub _ (fun _ => width b) (internalDegree b),sum_constant,handshaking]
  unfold missing rank width choose
  grind

theorem total_mu (b : Piece E) : pairs (μ b) b.ports=missing b := by
  have e := double_sum b.ports (μ b) (diag b)
  change total b.ports (deg b) = _ at e
  have f : (fun i j => μ b i j+μ b j i)=(fun i j => 2*μ b i j) := by
    funext i j; rw [sym b j i]; grind
  rw [f,pairs_scalar,handshake] at e
  grind

theorem two_degree (simple : Simple E) (hi : i ∈ b.ports) (hj : j ∈ b.ports)
    (ne : i ≠ j) : deg b i+deg b j ≤ missing b+1 := by
  let w (k l : V) := (mark i k+mark j k)*μ b k l
  have d (k : V) : w k k=0 := by unfold w; rw [diag]; grind
  have h : pairs (fun k l => w k l+w l k) b.ports ≤
      pairs (fun k l => μ b k l+liftPair (spike i j) k l) b.ports := by
    apply pair_le_off _ b.distinct
    intro k _ l _ kl
    have a := nn (b:=b) simple k l
    have c := le_one b k l
    unfold w liftPair spike mark
    rw [sym b l k]
    split <;> split <;> split <;> split <;> grind
  have row (k : V) : total b.ports (w k)=mark i k*deg b k+mark j k*deg b k := by
    unfold w deg
    rw [total_scalar]; grind
  rw [← double_sum _ _ d,sum_congr b.ports (fun k _ => row k),
      total_add b.ports (fun k => mark i k*deg b k) (fun k => mark j k*deg b k),
      mark_sum _ b.distinct i (deg b),mark_sum _ b.distinct j (deg b),
      ite_eq_left hi,ite_eq_left hj,pairs_add _ (μ b) (liftPair (spike i j)),
      total_mu,total_spike _ b.distinct hi hj ne] at h
  exact h

theorem bound (simple : Simple E) (degrees : ∀ k ∈ b.ports, d ≤ internalDegree b k)
    (hi : i ∈ b.ports) (hj : j ∈ b.ports) (ne : i ≠ j) :
    deg b i+deg b j ≤ (b.ports.length:Rat)-RecSpec.gap (width b) (missing b) d := by
  have a := two_degree simple hi hj ne
  have x := degrees i hi
  have y := degrees j hj
  have eq : (b.ports.length:Rat) = width b+1 := by unfold width; grind
  rw [degree b hi,degree b hj,RecSpec.gap,Rat.max_def]
  rw [degree b hi,degree b hj] at a
  split <;> grind

omit [DecidableEq V] in
theorem weighted (xs : List V) (w f : V → Rat) (nn : ∀ i, 0 ≤ w i) :
    (total xs (fun i => w i*f i))^2 ≤ total xs w * total xs (fun i => w i*(f i)^2) := by
  let a := total xs w
  let b := total xs (fun i => w i*f i)
  let c := total xs (fun i => w i*(f i)^2)
  have p (i : V) : 2*f i*b ≤ (f i)^2*a + c := by
    have h : total xs (fun j => (2*f i)*(w j*f j)) ≤
        total xs (fun j => (f i)^2*w j + w j*(f j)^2) := by
      apply sum_le_on
      intro j _
      have := Rat.mul_nonneg (nn j) (square (f i-f j))
      grind
    rw [total_scalar _ (2*f i) (fun j => w j*f j),
      total_add _ (fun j => (f i)^2*w j) (fun j => w j*(f j)^2),
      total_scalar _ ((f i)^2) w] at h
    exact h
  have q : total xs (fun i => (2*b)*(w i*f i)) ≤
      total xs (fun i => a*(w i*(f i)^2)+c*w i) := by
    apply sum_le_on
    intro i _
    have := Rat.mul_le_mul_of_nonneg_left (p i) (nn i)
    grind
  rw [total_scalar _ (2*b) (fun i => w i*f i),
    total_add _ (fun i => a*(w i*(f i)^2)) (fun i => c*w i),
    total_scalar _ a (fun i => w i*(f i)^2),total_scalar _ c w] at q
  unfold a b c at q
  grind

theorem poisson (con : Connected E) (hx : x ∈ b.ports) (hy : y ∈ b.ports) (hi : i ∈ b.ports) :
    let f := voltage con x y
    (b.ports.length:Rat)*f i-total b.ports f = mark x i-mark y i + L b f i := by
  have h := star_eq b (voltage con x y) i hi
  have z : total E (test (voltage con x y) (pin b i)) = pin b i x-pin b i y :=
    voltage_current con x y _
  rw [z] at h
  unfold pin at h
  rw [b.fixes _ hx,b.fixes _ hy] at h
  dsimp only
  grind

theorem at_poles (con : Connected E) (hx : x ∈ b.ports) (hy : y ∈ b.ports) (ne : x ≠ y) :
    L b (voltage con x y) x-L b (voltage con x y) y =
      (b.ports.length:Rat)*resistance con x y-2 := by
  have l := poisson con hx hy hx
  have r := poisson con hx hy hy
  dsimp only at l r
  rw [voltage_zero] at r
  simp only [mark,ne,Ne.symm ne,↓reduceIte] at l r
  unfold resistance
  grind

end Complement

variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}
    {x y i j : V} {d : Rat}

theorem complete_lower (con : Connected E) (simple : Simple E) (b : Piece E)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) (ne : x ≠ y) :
    2/(width b+1) ≤ resistance con x y := by
  have z := Complement.at_poles con hx hy ne
  have le : Complement.L b (voltage con x y) y ≤ Complement.L b (voltage con x y) x := by
    apply sum_le_on
    intro k _
    have u := voltage_upper con x y k
    have v := nonnegative con (voltage_current con x y) (voltage_zero con x y) k
    have l := Rat.mul_nonneg (Complement.nn (b:=b) simple y k) v
    have r := Rat.mul_nonneg (Complement.nn (b:=b) simple x k)
      (show 0 ≤ voltage con x y x-voltage con x y k by unfold resistance at u; grind)
    rw [voltage_zero]
    grind
  have p : 0 < width b+1 := by
    have := Rat.natCast_pos.mpr (List.length_pos_of_mem hx)
    unfold width; grind
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (by grind)]
  unfold width
  grind

namespace Complement

theorem norm_bound (simple : Simple E) (degrees : ∀ k ∈ b.ports, d ≤ internalDegree b k)
    (f : V → Rat) :
    total b.ports (fun i => (L b f i)^2) ≤
      ((b.ports.length:Rat)-RecSpec.gap (width b) (missing b) d)*Q b f := by
  let w (i j : V) := deg b i * (μ b i j*(f i-f j)^2)
  let c := (b.ports.length:Rat)-RecSpec.gap (width b) (missing b) d
  have z : total b.ports (fun i => (L b f i)^2) ≤
      total b.ports (fun i => total b.ports (w i)) := by
    apply sum_le_on
    intro i _
    unfold w
    rw [total_scalar _ (deg b i) (fun j => μ b i j*(f i-f j)^2)]
    exact weighted b.ports (μ b i) (fun j => f i-f j) (fun j => nn simple i j)
  have diag' (i : V) : w i i = 0 := by unfold w; grind
  rw [double_sum _ w diag'] at z
  apply Rat.le_trans z
  change _ ≤ c*Q b f
  unfold Q
  rw [← pairs_scalar]
  apply pair_le_off _ b.distinct
  intro i hi j hj ne
  have eq := sym b j i
  have h := Rat.mul_le_mul_of_nonneg_right (bound simple degrees hi hj ne)
    (Rat.mul_nonneg (nn (b:=b) simple i j) (square (f i-f j)))
  unfold w c
  rw [eq]; grind

theorem product (b : Piece E) (v f : V → Rat) :
    total b.ports (fun i => v i * L b f i) =
      pairs (fun i j => μ b i j*(v i-v j)*(f i-f j)) b.ports := by
  let w (i j : V) := v i * (μ b i j*(f i-f j))
  have row (i : V) : v i * L b f i = total b.ports (w i) :=
    (total_scalar b.ports (v i) _).symm
  have z (i : V) : w i i=0 := by unfold w; grind
  rw [sum_congr _ (fun i _ => row i),double_sum _ w z]
  apply pair_eq_on
  intro i _ j _
  unfold w
  rw [sym b j i]; grind

def dip (x y i : V) := mark x i-mark y i

theorem dip_test (b : Piece E) (hx : x ∈ b.ports) (hy : y ∈ b.ports) (w : V → Rat) :
    total b.ports (fun i => dip x y i*w i) = w x-w y := by
  have e : (fun i => dip x y i*w i)=(fun i => mark x i*w i-mark y i*w i) := by
    funext i; unfold dip; grind
  rw [e,sum_sub _ (fun i => mark x i*w i) (fun i => mark y i*w i),
    mark_sum _ b.distinct x w,mark_sum _ b.distinct y w,ite_eq_left hx,ite_eq_left hy]

theorem product_id (con : Connected E) (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    let f := voltage con x y
    (b.ports.length:Rat)*Q b f =
      total b.ports (fun i => dip x y i*L b f i)+total b.ports (fun i => (L b f i)^2) := by
  let f := voltage con x y
  let v (i : V) := dip x y i + L b f i
  have eq : total b.ports (fun i => v i * L b f i) =
      total b.ports (fun i => dip x y i*L b f i)+total b.ports (fun i => (L b f i)^2) := by
    rw [← total_add]
    apply sum_congr
    intro i _
    unfold v; grind
  dsimp only
  change (b.ports.length:Rat)*Q b f = _
  rw [← eq, product]
  unfold Q
  rw [← pairs_scalar]
  apply pair_eq_on
  intro i hi j hj
  have h (k : V) (hk : k ∈ b.ports) :
      v k = (b.ports.length:Rat)*f k-total b.ports f := (poisson con hx hy hk).symm
  rw [h i hi,h j hj]
  grind

theorem support (simple : Simple E) (b : Piece E) (v f : V → Rat) (g : Rat) :
    (2*g)*total b.ports (fun i => v i*L b f i) ≤ Q b v + g^2*Q b f := by
  rw [product]
  unfold Q
  rw [← pairs_scalar,← pairs_scalar,← pairs_add]
  apply pair_le_on
  intro i _ j _
  have := Rat.mul_nonneg (nn (b:=b) simple i j) (square (v i-v j-g*(f i-f j)))
  grind

theorem dip_formula (b : Piece E) (hx : x ∈ b.ports) (hy : y ∈ b.ports) (ne : x ≠ y) :
    Q b (dip x y) = deg b x+deg b y+2*μ b x y := by
  have a (i : V) : L b (dip x y) i = dip x y i * deg b i-μ b i x+μ b i y := by
    have z : L b (dip x y) i =
        total b.ports (fun j => dip x y i*μ b i j - mark x j*μ b i j+mark y j*μ b i j) := by
      apply sum_congr
      intro j _
      unfold dip; grind
    rw [z,total_add _ (fun j => dip x y i*μ b i j - mark x j*μ b i j) (fun j => mark y j*μ b i j),
      sum_sub _ (fun j => dip x y i*μ b i j) (fun j => mark x j*μ b i j),
      total_scalar _ _ (μ b i),mark_sum _ b.distinct x (μ b i),mark_sum _ b.distinct y (μ b i),
      ite_eq_left hx,ite_eq_left hy]
    rfl
  have q : Q b (dip x y) = total b.ports (fun i => dip x y i * L b (dip x y) i) := by
    rw [product]
    apply pair_eq_on
    intro i _ j _
    grind
  rw [q,dip_test b hx hy (L b (dip x y)),a,a,diag,diag,sym b y x]
  simp only [dip,mark,ne,Ne.symm ne,↓reduceIte]
  grind

theorem pair_bound (con : Connected E) (simple : Simple E)
    (degrees : ∀ k ∈ b.ports, d ≤ internalDegree b k)
    (hg : 0 < RecSpec.gap (width b) (missing b) d)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) (ne : x ≠ y) :
    RecSpec.gap (width b) (missing b) d*((b.ports.length:Rat)*resistance con x y-2) ≤
      deg b x+deg b y+2*μ b x y := by
  let g := RecSpec.gap (width b) (missing b) d
  let f := voltage con x y
  let z := total b.ports (fun i => dip x y i*L b f i)
  have a := norm_bound simple degrees f
  have l := product_id con hx hy
  change (b.ports.length:Rat)*Q b f = z+total b.ports (fun i => (L b f i)^2) at l
  have m : g*Q b f ≤ z := by unfold g; grind
  have t := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ g from Rat.le_of_lt hg)
  have u := support simple b (dip x y) f g
  rw [dip_formula b hx hy ne] at u
  have eq : z = (b.ports.length:Rat)*resistance con x y-2 :=
    (dip_test b hx hy (L b f)).trans (at_poles con hx hy ne)
  change g*_ ≤ _
  change (2*g)*z ≤ _ at u
  rw [← eq]
  grind

theorem row_estimate (con : Connected E) (simple : Simple E)
    (degrees : ∀ k ∈ b.ports, d ≤ internalDegree b k)
    (hg : 0 < RecSpec.gap (width b) (missing b) d) (hi : i ∈ b.ports) :
    RecSpec.gap (width b) (missing b) d*((b.ports.length:Rat)*Dsum con b i-2*width b) ≤
      (b.ports.length:Rat)*deg b i+2*missing b := by
  let g := RecSpec.gap (width b) (missing b) d
  let p := (b.ports.length:Rat)
  have h : total b.ports (fun j => g*(p*resistance con i j-2*(1-mark i j))) ≤
      total b.ports (fun j => (deg b i+deg b j)+2*μ b i j-mark i j*(2*deg b i)) := by
    apply sum_le_on
    intro j hj
    by_cases eq : i=j
    · subst j
      rw [show resistance con i i = 0 from voltage_zero _ _ _,diag,show mark i i=1 by simp [mark]]
      grind
    · have e := pair_bound con simple degrees hg hi hj eq
      rw [show mark i j=0 by simp [mark,eq]]
      unfold g p; grind
  rw [total_scalar _ g (fun j => p*resistance con i j-2*(1-mark i j)),
    sum_sub _ (fun j => p*resistance con i j) (fun j => 2*(1-mark i j)),total_scalar _ p (resistance con i),
    total_scalar _ 2 (fun j => 1-mark i j),sum_sub _ (fun _ => 1) (mark i),
    sum_constant,mark_total _ b.distinct i,ite_eq_left hi,
    sum_sub _ (fun j => (deg b i+deg b j)+2*μ b i j) (fun j => mark i j*(2*deg b i)),
    total_add _ (fun j => deg b i+deg b j) (fun j => 2*μ b i j),
    total_scalar _ 2 (μ b i),total_add _ (fun _ => deg b i) (deg b),sum_constant,handshake,
    mark_sum _ b.distinct i (fun _ => 2*deg b i),ite_eq_left hi] at h
  unfold g p at h
  unfold Dsum width deg at *
  grind

theorem kirchhoff (con : Connected E) (simple : Simple E)
    (degrees : ∀ k ∈ b.ports, d ≤ internalDegree b k)
    (hg : 0 < RecSpec.gap (width b) (missing b) d) (hi : i ∈ b.ports) :
    RecSpec.gap (width b) (missing b) d*(Ksum con b-width b) ≤ 2*missing b := by
  let g := RecSpec.gap (width b) (missing b) d
  let p := (b.ports.length:Rat)
  have h := sum_le_on b.ports (fun j hj => row_estimate con simple degrees hg hj)
  rw [total_scalar _ g (fun j => p*Dsum con b j-2*width b),
    sum_sub _ (fun j => p*Dsum con b j) (fun _ => 2*width b),
    total_scalar _ p (Dsum con b),sum_constant,
    total_add _ (fun j => p*deg b j) (fun _ => 2*missing b),
    total_scalar _ p (deg b),sum_constant,handshake] at h
  have q : total b.ports (Dsum con b) = 2*Ksum con b := by
    unfold Dsum Ksum
    rw [double_sum b.ports (resistance con) (fun j => voltage_zero con j j),← pairs_scalar]
    apply pair_eq_on
    intro j _ k _
    rw [resistance_symm con k j]
    grind
  rw [q] at h
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (List.length_pos_of_mem hi))
  unfold g p at h
  grind

end Complement
open Lollipop.Assembly.Complement

theorem spectral (con : Connected E) (simple : Simple E) (b : Piece E) {d : Rat}
    (degrees : ∀ i ∈ b.ports, d ≤ internalDegree b i)
    {i x y : V} (hi : i ∈ b.ports) (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    RecSpec.Spectral (width b) (missing b) d (Ksum con b) (Dsum con b i) (resistance con x y) := by
  intro hg
  have p : width b+1=(b.ports.length:Rat) := by unfold width; grind
  have k (j : V) (hj : j ∈ b.ports) : deg b j ≤ width b-d := by
    have := degrees j hj
    rw [degree b hj]; grind
  refine ⟨Complement.kirchhoff con simple degrees hg hi,?_,?_⟩
  · have t := Rat.mul_le_mul_of_nonneg_left (k i hi) (Rat.natCast_nonneg (a:=b.ports.length))
    have a := row_estimate con simple degrees hg hi
    rw [p]
    grind
  · have n := k x hx
    have m := k y hy
    rw [p]
    by_cases eq : x=y
    · subst y
      have z := deg_nonnegative simple b x
      have q : 0 ≤ missing b := by
        have := (sum_ge b.ports (deg b) (fun j _ => deg_nonnegative simple b j)).1
        rw [handshake] at this; grind
      rw [show resistance con x x=0 from voltage_zero _ _ _,Rat.min_def]
      split <;> grind
    have l := Complement.pair_bound con simple degrees hg hx hy eq
    have h := Complement.two_degree simple hx hy eq
    have w := le_one b x y
    rw [Rat.min_def]; split <;> grind

#print axioms complete_lower
#print axioms spectral


end Lollipop.Assembly

