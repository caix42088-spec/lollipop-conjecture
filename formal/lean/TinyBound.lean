import TinyTests
import AssemblyDeduction
import ShorterClique
namespace Lollipop.Assembly.Tiny
open Network Local Graph Forest
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {g : Census.Valid A vs} {b : Piece (edges A vs)} {i r u v : V} {N : Nat}

theorem get_root (s : Selected g N b i) (one : missing b=0 ∨ missing b=1)
    (hr : r ∈ b.ports) :
    ∃ u v, Setup b u v (missing b) ∧ r ≠ v ∧
      (missing b=1 → r=u → ∀ x ∈ b.ports, ∀ y ∈ b.ports, x ≠ y →
        (A x y = true ↔ ¬((x=v ∧ y=r) ∨ (x=r ∧ y=v)))) := by
  rcases one with e|e
  · obtain ⟨v,hv,ne⟩ := another b.distinct s.atom.1 r
    refine ⟨r,v,⟨hr,hv,Ne.symm ne,.inl ⟨e,?_⟩⟩,Ne.symm ne,?_⟩
    · intro x hx y hy ne
      rw [link_eq g b hx hy ne,zero_missing g b e x hx y hy ne];rfl
    · intro h;grind
  obtain ⟨u,hu,v,hv,ne,desc⟩ := one_missing g b e
  suffices aux : ∀ x ∈ b.ports, ∀ y ∈ b.ports, x ≠ y → r ≠ y →
      (∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j →
        (A i j = true ↔ ¬((i=x ∧ j=y) ∨ (i=y ∧ j=x)))) →
      Setup b x y (missing b) ∧ (missing b=1 → r=x →
        ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → (A i j = true ↔ ¬((i=y ∧ j=r) ∨ (i=r ∧ j=y)))) by
    by_cases h : r=v
    · have d := aux v hv u hu (Ne.symm ne) (by grind) (by
        intro i hi j hj he; have := desc i hi j hj he;grind)
      exact ⟨v,u,d.1,by grind,d.2⟩
    have d := aux u hu v hv ne h desc
    exact ⟨u,v,d.1,h,d.2⟩
  intro x hx y hy xy _ z
  refine ⟨⟨hx,hy,xy,.inr ⟨e,hx,hy,xy,e,?_⟩⟩,?_⟩
  · intro i hi j hj he
    rw [link_eq g b hi hj he]
    have := z i hi j hj he
    split <;> split <;> grind
  · intro _ _ i hi j hj he; have := z i hi j hj he; grind

theorem top_bound (s : Selected g N b i) (one : missing b=0 ∨ missing b=1)
    {γ : Rat} (nn : 0 ≤ γ) (hr : r ∈ b.ports) :
    rootScore g.con vs b γ r ≤ top (width b) (outside vs b) (missing b) γ := by
  obtain ⟨u,v,d,rv,_⟩ := get_root s one hr
  rw [d.score g.con s.large hr rv γ nn,show (b.ports.length:Rat)=width b+1 by unfold width; grind]
  unfold top mark
  rw [Rat.max_def]
  split <;> split <;> grind

theorem radius_bound (s : Selected g N b i) (one : missing b=0 ∨ missing b=1)
    (x : V) (hx : x ∈ b.ports) (y : V) (hy : y ∈ b.ports) :
    resistance g.con x y ≤ radius (width b) (missing b) := by
  have h := s.large
  unfold radius
  split
  · have z := complete_end g.con (simple_edges g) b hx hy (by assumption)
    apply Rat.le_of_mul_le_mul_right _ (by grind : 0 < width b+1)
    rw [Rat.div_mul_cancel (by grind)]
    grind
  · have z := dense_end g.con (simple_edges g) b hx hy
    change (width b-missing b)*resistance g.con x y ≤ _ at z
    rw [one.resolve_left (by assumption)] at z
    apply Rat.le_of_mul_le_mul_right _ (by grind : 0 < width b-1)
    rw [Rat.div_mul_cancel (by grind)]
    grind

theorem cross_cap (b : Piece (edges A vs)) (big : 2 ≤ width b) :
    cross vs b ≤ (outside vs b)^2*width b/(2*(width b+1)) := by
  let p := width b+1
  let t := outside vs b
  let z := extras vs b
  have e : (b.ports.length:Rat)=p := by unfold p width;grind
  have r : total b.ports z = t := sum_extras vs b
  have q : total b.ports (fun j => z j*(t-z j)) = 2*cross vs b := cross_total vs b
  have c : total b.ports (fun j => p^2*(z j*(t-z j))) ≤
      total b.ports (fun j => t^2+(p^2*t-2*p*t)*z j) := by
    apply sum_le_on
    intro j _
    have := Network.square (p*z j-t)
    grind
  rw [total_scalar _ _ (fun j => z j*(t-z j)),q,
    total_add _ (fun _ => t^2) (fun j => (p^2*t-2*p*t)*z j),sum_constant,e,
    total_scalar _ _ z,r] at c
  apply Rat.le_of_mul_le_mul_right _ (by grind : 0 < 2*(width b+1))
  rw [Rat.div_mul_cancel (by grind)]
  apply Rat.le_of_mul_le_mul_left _ (by grind : 0 < width b+1)
  unfold p t at c
  grind

theorem sharp_outer (s : Selected g N b i) (h : Single vs b)
    {M : Rat} (m : 4 ≤ ((edges A vs).length:Rat)) (sm : M ≤ 1)
    (diam : ∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance g.con x y ≤ M) :
    outer g.con vs b ≤ (2*((edges A vs).length:Rat)*M-4*M^2)*cross vs b := by
  let z := extras vs b
  let k := 2*((edges A vs).length:Rat)*M-4*M^2
  have eq : k*cross vs b = pairs (fun i j => k*(z i*z j)) b.ports :=
    (pairs_scalar b.ports _ (fun i j => z i*z j)).symm
  rw [eq]
  apply pair_le_off _ b.distinct
  intro x hx y hy _
  have a := quad_point (g:=g) s.atom s.large hx hy M
  have c := Rat.mul_le_mul_of_nonneg_left (diam x hx y hy)
    (show 0 ≤ 2*((edges A vs).length:Rat)-8*M by grind)
  have q : W (hittingTime g.con) x y ≤ k := by
    change W (Census.time g) x y ≤ _
    unfold k
    grind
  rw [Rat.mul_comm k]
  exact Rat.mul_le_mul_of_nonneg_left q (Rat.mul_nonneg (extras_nn g.con h hx) (extras_nn g.con h hy))


theorem global (s : Selected g N b i) (h : Single vs b)
    (one : missing b=0 ∨ missing b=1) {γ : Rat} (nn : 0 ≤ γ)
    (m : 4 ≤ ((edges A vs).length:Rat)) (sm : radius (width b) (missing b) ≤ 1)
    (positive : 0 < outside vs b) :
    let M := radius (width b) (missing b)
    charge g.con vs b γ ≤ top (width b) (outside vs b) (missing b) γ +
      bonus (edges A vs).length (width b) M*cross vs b := by
  let t := outside vs b
  let z := extras vs b
  let M := radius (width b) (missing b)
  let D := row (width b) M
  let U := top (width b) t (missing b) γ
  let I := fun r => pairs (W (concentrated g.con b t r)) b.ports
  let C := fun r => column b γ (concentrated g.con b t r) r
  have diam := radius_bound s one
  have rd (j : V) (hj : j ∈ b.ports) : total b.ports (resistance g.con j) ≤ D := by
    have a := row_cycle g.con s.atom s.large hj
    have e := row_cap g.con b j hj M (fun y hy _ => diam j hj y hy)
    unfold D row
    rw [Rat.min_def]
    split <;> grind
  have nt : 0 ≤ t := Rat.le_of_lt positive
  have a : t * inner g.con b ≤ total b.ports (fun r => z r * I r) := inner_average g.con h
  have c : linear g.con vs b γ ≤ total b.ports (fun r => z r * C r) + 4*D*cross vs b :=
    linear_cap g.con h γ rd
  have l := Rat.mul_le_mul_of_nonneg_left c nt
  have o := Rat.mul_le_mul_of_nonneg_left (sharp_outer s h m sm diam) nt
  have up : total b.ports (fun r => z r * I r + t * (z r * C r)) ≤
      total b.ports (fun r => U * z r) := by
    apply sum_le_on
    intro r hr
    have e : I r+t*C r ≤ U := top_bound s one nn hr
    have v := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ z r from extras_nn g.con h hr)
    grind
  rw [total_add _ (fun r => z r*I r) (fun r => t*(z r*C r)),
    total_scalar _ t (fun r => z r*C r),total_scalar _ U z,show total b.ports z=t from sum_extras vs b] at up
  apply Rat.le_of_mul_le_mul_left _ positive
  change t * (inner g.con b + linear g.con vs b γ + outer g.con vs b) ≤
    t*(U+(2*((edges A vs).length:Rat)*M-4*M^2+4*D)*cross vs b)
  unfold M
  grind

#print axioms global
end Lollipop.Assembly.Tiny
