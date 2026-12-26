/-
  A strict comparison does not require the exact score of the ordinary
  root of K_p-e. The two exceptional target columns cost at most three
  extra steps per entry. This is enough for tails of length at least six.
-/
import AssemblyRoute
import DenseEnd

namespace Lollipop.Assembly.Forest
open Network Local Endpoints
set_option maxHeartbeats 3500000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}
    {u v r i j : V} {vs : List V}

structure Hole (b : Piece E) (u v : V) : Prop where
  left : u ∈ b.ports
  right : v ∈ b.ports
  ne : u ≠ v
  missing : choose (width b) - rank b = 1
  links : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
    total E (link b i j) = if (i=u ∧ j=v) ∨ (i=v ∧ j=u) then 0 else 1

def ends (u v i : V) := mark u i + mark v i

theorem Hole.remove (h : Hole b u v) (w : V → V → Rat) (sym : ∀ i j, w i j = w j i) :
    total E (Clip.bill b w) = pairs w b.ports - w u v := by
  let m := liftPair (spike u v)
  have eq : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
      total E (link b i j) * w i j = w i j - w u v*m i j := by
    intro i hi j hj ne
    rw [h.links i hi j hj ne]
    have un := h.ne
    have s := sym v u
    unfold m liftPair spike mark
    grind (splits := 13)
  have id : pairs (fun i j => total E (link b i j) * w i j) b.ports =
      pairs (fun i j => w i j - w u v*m i j) b.ports := by
    apply Rat.le_antisymm <;> apply pair_le_off _ b.distinct <;> intro i hi j hj ne <;>
      rw [eq i hi j hj ne] <;> exact Rat.le_refl
  unfold Clip.bill
  rw [weighted_edges b w sym,id,pair_sub _ w (fun i j => w u v * m i j),
    pairs_scalar _ (w u v) m]
  have one : pairs m b.ports = 1 := total_spike _ b.distinct h.left h.right h.ne
  rw [one,Rat.mul_one]

theorem Hole.source (h : Hole b u v) (con : Connected E) (hi : i ∈ b.ports)
    (hj : j ∈ b.ports) {k : V} (hk : k ∈ b.ports) :
    let φ := voltage con i j
    (b.ports.length : Rat) * φ k - total b.ports φ =
      mark k i - mark k j + (mark k u-mark k v)*(φ u-φ v) := by
  let φ := voltage con i j
  let w := liftPair (star φ k)
  have sym : ∀ a c, w a c = w c a := by intro a c; unfold w liftPair; grind
  have e := h.remove w sym
  have left : total E (Clip.bill b w) = mark k i - mark k j := by
    have eq : total E (Clip.bill b w) = total E (test φ (pin b k)) :=
      sum_congr E (edge_star b φ k)
    have f : total E (test φ (pin b k)) = pin b k i - pin b k j :=
      voltage_current con i j _
    rw [eq,f]
    unfold pin
    rw [b.fixes i hi,b.fixes j hj]
    unfold mark
    grind
  have full : pairs w b.ports = (b.ports.length : Rat)*φ k-total b.ports φ :=
    total_star _ b.distinct _ _ hk
  rw [left,full] at e
  change (b.ports.length : Rat) * φ k - total b.ports φ =
      mark k i - mark k j + (mark k u-mark k v)*(φ u-φ v)
  unfold w liftPair star at e
  grind

omit [DecidableEq V] in
theorem pair_linear (ys : List V) (f : V → Rat) :
    pairs (fun i j => f i + f j) ys = ((ys.length : Rat)-1)*total ys f := by
  induction ys with
  | nil => simp [total,pairs] <;> grind
  | cons x ys ih =>
    rw [pairs,ih,total_add ys (fun _ => f x) f,sum_constant,cons_total,List.length_cons]
    grind

theorem Hole.core_le (h : Hole b u v) (con : Connected E) (hi : i ∈ b.ports)
    (hj : j ∈ b.ports) :
    core con b i j ≤ width b * total b.ports (voltage con i j) := by
  let φ := voltage con i j
  let w := fun k l => φ k + φ l
  have eq : core con b i j = total E (Clip.bill b w) := by
    apply sum_congr
    intro e _
    unfold Clip.bill w φ weight
    rw [voltage_fixed con hi hj,voltage_fixed con hi hj]
  have sum : pairs w b.ports = width b * total b.ports φ := pair_linear b.ports φ
  have nn : ∀ k, 0 ≤ φ k :=
    nonnegative con (voltage_current con i j) (voltage_zero con i j)
  have cap : 0 ≤ w u v := Rat.add_nonneg (nn u) (nn v)
  rw [eq,h.remove w (fun _ _ => Rat.add_comm _ _),sum]
  change width b * total b.ports φ - w u v ≤ width b * total b.ports φ
  grind

theorem Hole.sum_le (h : Hole b u v) (con : Connected E) (hi : i ∈ b.ports)
    (hj : j ∈ b.ports) :
    total b.ports (voltage con i j) ≤ 1 + ends u v j * resistance con i j := by
  have e := h.source con hi hj hj
  dsimp only at e
  rw [voltage_zero] at e
  have nn := nonnegative con (voltage_current con i j) (voltage_zero con i j)
  have a := nn u
  have c := nn v
  have d := voltage_upper con i j u
  have l := voltage_upper con i j v
  have ne := h.ne
  have l1 : 0 ≤ mark j i := by unfold mark; split <;> grind
  have l2 : mark j j = 1 := by simp [mark]
  rw [l2] at e
  unfold ends
  by_cases ju : j = u
  · simp only [mark,ju,ne,Ne.symm ne,↓reduceIte] at e l1 ⊢
    grind
  by_cases jv : j = v
  · simp only [mark,jv,ne,Ne.symm ne,↓reduceIte] at e l1 ⊢
    grind
  simp only [mark,ju,jv,Ne.symm ju,Ne.symm jv,↓reduceIte] at e l1 ⊢
  grind

theorem Hole.root_le (h : Hole b u v) (con : Connected E) (hi : i ∈ b.ports)
    (hj : j ∈ b.ports) (hr : r ∈ b.ports) (ru : r ≠ u) (rv : r ≠ v) :
    (b.ports.length : Rat)*voltage con i j r ≤ total b.ports (voltage con i j) + mark r i := by
  have e := h.source con hi hj hr
  dsimp only at e
  simp only [mark,ru,rv,↓reduceIte] at e
  unfold mark
  grind

omit [DecidableEq V] in
private theorem estimate {p t a c R S m e : Rat}
    (big : 8 ≤ p) (tn : 0 ≤ t) (tp : t ≤ p) (rn : 0 ≤ R)
    (diam : (p-2)*R ≤ 2) (sum : S ≤ 1+e*R) (root : p*a ≤ S+m)
    (corele : c ≤ (p-1)*S) (nn : 0 ≤ e) :
    p*(c + 2*t*a) ≤ p*(p-1) + 2*t*(1+m) + 3*p*e := by
  have cp := Rat.mul_le_mul_of_nonneg_left corele (show 0 ≤ p by grind)
  have rp := Rat.mul_le_mul_of_nonneg_left root (show 0 ≤ 2*t by grind)
  have sq := square p
  have coeff : 0 ≤ p*(p-1)+2*t := by
    have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ p-1 by grind)
    grind
  have sp := Rat.mul_le_mul_of_nonneg_left sum coeff
  have lower := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ p-8 by grind)
  have cmp : 2*(p*(p-1)+2*t) ≤ 3*p*(p-2) := by grind
  have dr := Rat.mul_le_mul_of_nonneg_right cmp rn
  have bound := Rat.mul_le_mul_of_nonneg_left diam (show 0 ≤ 3*p by grind)
  have final := Rat.mul_le_mul_of_nonneg_right
    (show (p*(p-1)+2*t)*R ≤ 3*p by grind) nn
  grind

theorem ends_nn (u v i : V) : 0 ≤ ends u v i := by
  unfold ends mark
  split <;> split <;> grind

theorem Hole.ordinary (h : Hole b u v) (con : Connected E) (simple : Simple E)
    (big : 8 ≤ (b.ports.length : Rat)) {t : Rat} (tn : 0 ≤ t) (tp : t ≤ b.ports.length)
    (hr : r ∈ b.ports) (ru : r ≠ u) (rv : r ≠ v)
    (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    (b.ports.length : Rat) * concentrated con b t r i j ≤
      (b.ports.length : Rat)*width b + 2*t*(1+mark r i) + 3*(b.ports.length : Rat)*ends u v j := by
  have d := dense_end con simple b hi hj
  rw [h.missing] at d
  unfold width at d
  exact estimate big tn tp (resistance_nonneg con i j)
    (by grind) (h.sum_le con hi hj) (h.root_le con hi hj hr ru rv)
    (h.core_le con hi hj) (ends_nn _ _ _)

theorem Hole.mixed_le (h : Hole b u v) (con : Connected E) (simple : Simple E)
    (big : 8 ≤ (b.ports.length : Rat)) {t γ : Rat} (tn : 0 ≤ t)
    (tp : t ≤ b.ports.length) (reserve : 7 ≤ γ)
    (hr : r ∈ b.ports) (ru : r ≠ u) (rv : r ≠ v) (hi : i ∈ b.ports) :
    mixed γ (concentrated con b t r) i r ≤ width b := by
  have first : concentrated con b t r i r ≤ width b := by
    have s := h.sum_le con hi hr
    have ez : ends u v r = 0 := by simp [ends,mark,Ne.symm ru,Ne.symm rv] <;> grind
    rw [ez] at s
    have p : 0 ≤ width b := by unfold width; grind
    have m := Rat.mul_le_mul_of_nonneg_left (show total b.ports (voltage con i r) ≤ 1 by grind) p
    have c := h.core_le con hi hr
    unfold concentrated
    rw [voltage_zero]
    grind
  have second : concentrated con b t r r i - γ ≤ width b := by
    have a := h.ordinary con simple big tn tp hr ru rv hr hi
    have m : mark r r = 1 := by simp [mark]
    rw [m] at a
    have e : ends u v i ≤ 1 := by
      have := h.ne
      unfold ends mark
      split <;> split <;> grind
    have p : 0 < (b.ports.length : Rat) := by grind
    have l := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt p)
    have c := Rat.mul_le_mul_of_nonneg_left reserve (Rat.le_of_lt p)
    apply Rat.le_of_mul_le_mul_left _ p
    grind
  unfold mixed
  rw [Rat.max_def]
  split <;> grind

theorem concentrated_diag (con : Connected E) (b : Piece E) (t : Rat) (r : V) :
    concentrated con b t r r r = 0 := by
  have v : voltage con r r = fun _ => 0 := by
    funext i
    have a := voltage_upper con r r i
    rw [resistance_diagonal] at a
    have c := nonnegative con (voltage_current con r r) (voltage_zero con r r) i
    grind
  unfold concentrated core
  rw [v]
  have e : (fun e => keeps b e * weight (fun _ => 0) e) = (fun _ => 0) := by
    funext e
    unfold weight
    grind
  rw [e,sum_zero]
  grind

theorem Hole.column_le (h : Hole b u v) (con : Connected E) (simple : Simple E)
    (big : 8 ≤ (b.ports.length : Rat)) {t γ : Rat} (tn : 0 ≤ t)
    (tp : t ≤ b.ports.length) (reserve : 7 ≤ γ)
    (hr : r ∈ b.ports) (ru : r ≠ u) (rv : r ≠ v) :
    column b γ (concentrated con b t r) r ≤ (width b)^2 := by
  have upper : column b γ (concentrated con b t r) r ≤
      total b.ports (fun i => width b - mark r i * width b) := by
    apply sum_le_on
    intro i hi
    by_cases eq : r = i
    · subst i
      unfold mixed
      rw [concentrated_diag,Rat.max_def]
      simp [mark] <;> grind
    · have a := h.mixed_le con simple big tn tp reserve hr ru rv hi
      simp [mark,eq] <;> grind
  rw [sum_sub _ (fun _ => width b) (fun i => mark r i * width b),
    sum_constant, mark_sum _ b.distinct r (fun _ => width b), ite_eq_left hr] at upper
  unfold width at *
  grind

theorem Hole.inner_le (h : Hole b u v) (con : Connected E) (simple : Simple E)
    (big : 8 ≤ (b.ports.length : Rat)) {t : Rat} (tn : 0 ≤ t)
    (tp : t ≤ b.ports.length)
    (hr : r ∈ b.ports) (ru : r ≠ u) (rv : r ≠ v) :
    let p : Rat := b.ports.length
    p * pairs (W (concentrated con b t r)) b.ports ≤
      choose p * (p * width b + 2*t) + width b * (2*t + 6*p) := by
  let p : Rat := b.ports.length
  let f := fun i => 2*t*mark r i + 3*p*ends u v i
  let c := p*width b + 2*t
  have nn (i : V) : 0 ≤ 2*t*mark r i := by unfold mark; split <;> grind
  have ep (i : V) : 0 ≤ 3*p*ends u v i :=
    Rat.mul_nonneg (by unfold p; grind) (ends_nn _ _ _)
  have both {i j : V} (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
      p * concentrated con b t r i j ≤ c + (f i + f j) := by
    have a := h.ordinary con simple big tn tp hr ru rv hi hj
    have := nn j
    have := ep i
    unfold c f p at *
    grind
  have sum : pairs (fun i j => p * W (concentrated con b t r) i j) b.ports ≤
      pairs (fun i j => c + (f i + f j)) b.ports := by
    apply pair_le_on
    intro i hi j hj
    have a := both hi hj
    have d := both hj hi
    unfold W
    rw [Rat.max_def]
    split <;> grind
  have val : total b.ports f = 2*t + 6*p := by
    unfold f ends
    rw [total_add _ (fun i => 2*t*mark r i) (fun i => 3*p*(mark u i+mark v i)),
      total_scalar _ (2*t) (mark r),total_scalar _ (3*p) (fun i => mark u i+mark v i),
      total_add _ (mark u) (mark v),mark_total _ b.distinct r,mark_total _ b.distinct u,
      mark_total _ b.distinct v,ite_eq_left hr,ite_eq_left h.left,ite_eq_left h.right]
    grind
  rw [pairs_scalar _ p (W _),pairs_add _ (fun _ _ => c) (fun i j => f i + f j),
    pair_linear _ f,val] at sum
  have n : pairs (fun _ _ => c) b.ports = choose p*c := by
    have := pair_constant b.ports c
    unfold choose p
    grind
  rw [n] at sum
  exact sum

/-- Explicit polynomial upper bound at an ordinary root. -/
theorem Hole.root_le_poly (h : Hole b u v) (con : Connected E) (simple : Simple E)
    (big : 8 ≤ (b.ports.length : Rat)) {γ : Rat} (tn : 0 ≤ outside vs b)
    (tp : outside vs b ≤ b.ports.length) (reserve : 7 ≤ γ)
    (hr : r ∈ b.ports) (ru : r ≠ u) (rv : r ≠ v) :
    let p : Rat := b.ports.length
    let t := outside vs b
    p * rootScore con vs b γ r ≤
      choose p * (p * width b + 2*t) + width b * (2*t + 6*p) + p*t*(width b)^2 := by
  have a := h.inner_le con simple big tn tp hr ru rv
  have q := h.column_le con simple big tn tp reserve hr ru rv
  have c := Rat.mul_le_mul_of_nonneg_left q
    (Rat.mul_nonneg (show 0 ≤ (b.ports.length : Rat) by grind) tn)
  dsimp only [rootScore] at a ⊢
  grind

#print axioms Hole.source
#print axioms Hole.root_le_poly
end Lollipop.Assembly.Forest

