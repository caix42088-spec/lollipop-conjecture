/-
  Equation (6) for exact graph resistance sums and for certified
  upper bounds. We take the supporting line of -4R² at the proposed
  upper average. The interval checks guarantee a nonnegative slope.
-/
import AssemblyVariation
import AssemblyTransfer
namespace Lollipop.Assembly
open Network Local Graph
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {b : Piece (edges A vs)} {g : Census.Valid A vs} {i j : V}

omit [DecidableEq V] in
theorem quad_point (atom : Atom b) (large : 2 ≤ width b)
    (hx : i ∈ b.ports) (hy : j ∈ b.ports) (c : Rat) :
    W (Census.time g) i j ≤ (2*((edges A vs).length:Rat)-8*c) * resistance g.con i j + 4*c^2 := by
  have l := Coarea.hitting g.con atom large hx hy
  have r := Coarea.hitting g.con atom large hy hx
  rw [resistance_symm g.con j i] at r
  have h := commute_canonical g.con i j
  have := Network.square (resistance g.con i j-c)
  change max (hittingTime g.con i j) (hittingTime g.con j i) ≤ _
  rw [Rat.max_def]
  split <;> grind

private theorem supporting {m p a u : Rat} (pos : 0 < a) (le : p ≤ m) (cap : 4*u ≤ a*p) :
    0 ≤ 2*m - 8*(u/a) ∧ (u/a)*a = u ∧ (4*u^2/a)*a = 4*u^2 := by
  have nz : a ≠ 0 := by grind
  have first : (u/a)*a = u := Rat.div_mul_cancel nz
  refine ⟨?_,first,Rat.div_mul_cancel nz⟩
  have := Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt pos)
  apply Rat.le_of_mul_le_mul_left _ pos
  grind

theorem improved_row (g : Census.Valid A vs) (atom : Atom b) (large : 2 ≤ width b)
    (u : Estimate b) (ded : u.δ = delta b) (row : i ∈ b.ports)
    {D : Rat} (le : u.D ≤ D) (edges_le : width b+1 ≤ ((edges A vs).length:Rat))
    (cap : 4*D ≤ width b*(width b+1)) :
    total b.ports (W (Census.time g) i) ≤
      2*((edges A vs).length:Rat)*D-max (delta b*width b) (4*D^2/width b) := by
  let c := D/width b
  let q := 2*((edges A vs).length:Rat)
  have pos : 0 < width b := by grind
  obtain ⟨nn,eq,r⟩ := supporting pos edges_le cap
  have h : total b.ports (W (Census.time g) i) ≤
      total b.ports (fun j => (q-8*c)*resistance g.con i j + (4*c^2-mark i j*(4*c^2))) := by
    apply sum_le_on
    intro j hj
    by_cases ne : i = j
    · subst j
      have z : resistance g.con i i = 0 := voltage_zero g.con i i
      rw [Wdiag (Census.time g) (E:=edges A vs) (hittingTime_equation g.con),z]
      simp [mark] <;> grind
    · have y := quad_point (g:=g) atom large row hj c
      simp [mark,ne] <;> unfold q <;> grind
  rw [total_add _ (fun j => (q-8*c)*resistance g.con i j) (fun j => 4*c^2-mark i j*(4*c^2)),
      total_scalar _ _ (resistance g.con i),sum_sub _ (fun _ => 4*c^2) (fun j => mark i j*(4*c^2)),
      sum_constant,mark_sum _ b.distinct i (fun _ => 4*c^2),ite_eq_left row] at h
  have grow := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans ((canonical_sums g.con u).2.2 _ row) le) nn
  have size : (b.ports.length:Rat) = width b+1 := by unfold width; grind
  rw [size] at h
  have exactC : 4*D^2/width b = 4*c*D := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ pos <;> unfold c <;> grind
  have lin := row_bound (Census.time g) u (hittingTime_equation g.con) i row
  rw [size,ded] at lin
  have rise := Rat.mul_le_mul_of_nonneg_left le
    (show 0 ≤ q from Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  change c*width b = D at eq
  change (q-8*c)*_ ≤ (q-8*c)*_ at grow
  change _ ≤ q*D - _
  rw [Rat.max_def]
  split
  · rw [exactC]
    have mul := congrArg (fun x => c*x) eq
    grind
  · change _ ≤ q*u.D - _ at lin
    grind

theorem corrected_point (g : Census.Valid A vs) (atom : Atom b) (large : 2 ≤ width b)
    (u : Estimate b) (ded : u.δ = delta b) (hx : i ∈ b.ports) (hy : j ∈ b.ports)
    (ne : i ≠ j) (c : Rat) :
    W (Census.time g) i j ≤ (2*((edges A vs).length:Rat)-8*c)*resistance g.con i j + 4*c^2 +
      total (edges A vs) (link b i j)*(8*c*resistance g.con i j-delta b-4*c^2) := by
  rw [Forest.link_eq g b hx hy ne]
  split
  · have h := pointwise (Census.time g) u (hittingTime_equation g.con) hx hy ne
    rw [ded,resistance_eq g.con u hx hy] at h
    grind
  · have := quad_point (g:=g) atom large hx hy c
    grind

theorem count_correction (g : Census.Valid A vs) (b : Piece (edges A vs))
    (ho : i ∈ b.ports) (c r : Rat) :
    pairs (fun x y => total (edges A vs) (link b x y)*(8*c*resistance g.con x y-r-4*c^2)) b.ports =
      8*c*width b-(r+4*c^2)*edgeCount b := by
  let w := fun x y => 8*c*resistance g.con x y-r-4*c^2
  have sym : ∀ i j, w i j=w j i := by intro i j; unfold w; rw [resistance_symm g.con i j]
  rw [← weighted_edges b w sym]
  have eq : (fun e => keeps b e * w (b.proj e.1) (b.proj e.2)) =
      (fun e => 8*c*resistance g.con (b.proj e.1) (b.proj e.2) - (r+4*c^2)*keeps b e) := by
    funext e
    unfold keeps w
    split
    · next h =>
      rw [h,show resistance g.con (b.proj e.2) (b.proj e.2) = 0 from voltage_zero g.con _ _]
      grind
    · grind
  rw [eq,sum_sub _ (fun e => 8*c*resistance g.con (b.proj e.1) (b.proj e.2))
      (fun e => (r+4*c^2)*keeps b e),total_scalar (edges A vs) (8*c)
      (fun e => resistance g.con (b.proj e.1) (b.proj e.2)),total_scalar _ _ (keeps b),
      block_foster g.con b i ho]
  rfl


theorem improved_pairs (g : Census.Valid A vs) (atom : Atom b) (large : 2 ≤ width b)
    (u : Estimate b) (ded : u.δ = delta b) (positive : 0 < missing b)
    {K : Rat} (le : u.K ≤ K) (edges_le : width b+1 ≤ ((edges A vs).length:Rat))
    (cap : 4*(K-width b) ≤ missing b*(width b+1)) :
    pairs (W (Census.time g)) b.ports ≤ 2*((edges A vs).length:Rat)*K -
      max (delta b*choose (width b+1)) (delta b*edgeCount b + 4*(K-width b)^2/missing b) := by
  let c := (K-width b)/missing b
  let q := 2*((edges A vs).length:Rat)
  obtain ⟨nn,eq,r⟩ := supporting positive edges_le cap
  have exactC : 4*(K-width b)^2/missing b = 4*c*(K-width b) := by
    change c*missing b = K-width b at eq
    have h : missing b*(4*c*(K-width b)) = 4*(K-width b)^2 := by
      rw [show missing b*(4*c*(K-width b)) = 4*(c*missing b)*(K-width b) by grind,eq]
      grind
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ positive <;> grind
  let f := fun x y => (q-8*c)*resistance g.con x y
  let k := fun x y => total (edges A vs) (link b x y)*(8*c*resistance g.con x y-delta b-4*c^2)
  have h : pairs (W (Census.time g)) b.ports ≤ pairs (fun x y => f x y + 4*c^2 + k x y) b.ports :=
    pair_le_off b.ports b.distinct (fun _ hx _ hy ne => corrected_point g atom large u ded hx hy ne c)
  obtain ⟨o,ho,_⟩ := u.attained
  rw [pairs_add _ (fun i j => f i j+4*c^2) k,pairs_add _ f (fun _ _ => 4*c^2)] at h
  unfold f k at h
  rw [pairs_scalar _ (q-8*c) (resistance g.con),count_correction g b ho c (delta b)] at h
  have Ktrue := (canonical_sums g.con u).1
  rw [← Ktrue] at h
  have size : (b.ports.length:Rat) = width b+1 := by unfold width; grind
  have lin := pair_bound (Census.time g) u (hittingTime_equation g.con)
  rw [size,ded] at lin
  have rise := Rat.mul_le_mul_of_nonneg_left le
    (show 0 ≤ q from Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have grow := Rat.mul_le_mul_of_nonneg_left le nn
  change (q-8*c)*u.K ≤ (q-8*c)*K at grow
  change _ ≤ q*K - _
  rw [Rat.max_def]
  split
  · rw [exactC]
    have count : pairs (fun _ _ => 4*c^2) b.ports =
        4*c^2*(edgeCount b + missing b) := by
      have co := pair_constant b.ports (4*c^2)
      rw [size] at co
      unfold missing choose rank
      grind
    rw [count] at h
    change c*missing b = K-width b at eq
    have mul := congrArg (fun x => c*x) eq
    grind
  · change _ ≤ q*u.K - _ at lin
    grind

def refined (h t m A δ K D : Rat) :=
  2*m*(K+t*D) -
    (max (δ*choose (h+1)) (δ*(choose (h+1)-A) + 4*(K-h)^2/A) +
      t*max (δ*h) (4*D^2/h))

/-- The full local (6) including branch multiplicities. The two cap
    conditions are precisely the monotone-substitution checks. -/
theorem refined_routed (g : Census.Valid A vs) (atom : Atom b) (large : 2 ≤ width b)
    (u : Estimate b) (ded : u.δ = delta b) (positive : 0 < missing b)
    {K D : Rat} (leK : u.K ≤ K) (leD : u.D ≤ D)
    (edges_le : width b+1 ≤ ((edges A vs).length:Rat))
    (capK : 4*(K-width b) ≤ missing b*(width b+1))
    (capD : 4*D ≤ width b*(width b+1)) :
    routed (Census.time g) vs b ≤ refined (width b) (Forest.outside vs b) (edges A vs).length
        (missing b) (delta b) K D + 2*((edges A vs).length:Rat)*u.M*Forest.cross vs b := by
  let H := Census.time g
  let z := Forest.extras vs b
  let w := fun i j => W H (b.proj i) (b.proj j)
  let y := fun i => z (b.proj i)
  have hit : Solves (edges A vs) H := hittingTime_equation g.con
  have eq : pairs w b.ports = pairs (W H) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold w
    rw [b.fixes _ hi,b.fixes _ hj]
  have p := improved_pairs g atom large u ded positive leK edges_le capK
  unfold H at eq
  rw [← eq] at p
  have r : ∀ i, total b.ports (w i) ≤ 2*((edges A vs).length:Rat)*D -
      max (delta b*width b) (4*D^2/width b) := by
    intro i
    have e : total b.ports (w i) = total b.ports (W H (b.proj i)) :=
      sum_congr _ (by intro j hj; unfold w; rw [b.fixes j hj])
    rw [e]
    exact improved_row g atom large u ded (b.port i) leD edges_le capD
  have k := local_bound b.ports w y (fun _ => Wdiag H hit _) (fun _ _ => Wsym H _ _)
    (fun i => (Forest.fibre_lower g.con g.nd g.full (b.port i)).1) p r
    (fun i j => entry_bound H u hit (b.port i) (b.port j))
  have c : routed H vs b = pairs (fun i j => (1+y i)*(1+y j)*w i j) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold y w z Forest.extras
    rw [b.fixes i hi,b.fixes j hj]
    grind
  have cross : pairs (fun i j => y i*y j) b.ports = Forest.cross vs b := by
    apply pair_eq_on
    intro i hi j hj
    unfold y
    rw [b.fixes i hi,b.fixes j hj]
  have e : total b.ports y = total b.ports z :=
    sum_congr _ (by intro i hi; unfold y; rw [b.fixes i hi])
  have total_z : total b.ports z = Forest.outside vs b := Forest.sum_extras vs b
  rw [← c,cross,e,total_z] at k
  have cnt : choose (width b+1)-missing b = edgeCount b := by unfold missing rank choose; grind
  unfold refined
  rw [cnt]
  unfold H at k
  grind

#print axioms Lollipop.Assembly.improved_pairs
#print axioms Lollipop.Assembly.improved_row
#print axioms Lollipop.Assembly.refined_routed
end Lollipop.Assembly
