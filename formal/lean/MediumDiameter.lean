import AssemblyLarge

namespace Lollipop.Assembly
open Network Local Graph Clip
set_option maxHeartbeats 3200000

namespace Medium
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {φ : V → Rat}
variable {c : Rat}

theorem span_cap {x y : V} (f : UnitCurrent E x y φ) (simple : Simple E)
    (b : Piece E) (big : 72 ≤ width b) (reg : c=2 ∨ c=4) (few : missing b ≤ c*width b)
    {u v : V} (hu : u ∈ b.ports) (hv : v ∈ b.ports)
    (du : width b ≤ 6 * internalDegree b u) (dv : width b ≤ 6 * internalDegree b v) :
    200 * (φ u - φ v) ≤ 25*c+2 := by
  by_cases ord : φ v ≤ φ u
  case neg => grind
  let D := φ u - φ v
  let w := fun i => clip (φ v) (φ u) (φ i)
  let p : Rat := b.ports.length
  let μ := total b.ports w / p
  let z := fun i => w i - μ
  have pn : 73 ≤ p := by unfold p; unfold width at big; grind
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
  have first : 12*z u ≤ 1 + P := by
    by_cases h : 0 ≤ z u
    · have := Rat.mul_le_mul_of_nonneg_left (show 12 ≤ internalDegree b u by grind) h
      grind
    · grind
  have second : 12*(-z v) ≤ 1 + P := by
    by_cases h : 0 ≤ -z v
    · have := Rat.mul_le_mul_of_nonneg_left (show 12 ≤ internalDegree b v by grind) h
      grind
    · grind
  have dnn : 0 ≤ D := by unfold D; grind
  have ep : width b = p-1 := rfl
  have le : P ≤ 1/72 + c*D := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < p by grind)
    have a := Rat.mul_le_mul_of_nonneg_right few dnn
    unfold missing at a
    rw [ep] at a cap
    rcases reg with e|e <;> subst c <;> grind
  change 200*D ≤ 25*c+2
  rcases reg with e|e <;> subst c <;> grind

theorem interval (s : Line b φ) {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (simple : Simple E) (large : 2 ≤ s.h)
    (big : 72 ≤ width b) (reg : c=2 ∨ c=4) (few : missing b ≤ c*width b)
    (k : Nat) (xs : List V) (len : xs.length = k)
    (a d : Nat) (ad : a ≤ d) (dh : d ≤ s.h)
    (cover : ∀ j, a ≤ j → j ≤ d → s.pt j ∈ light b → s.pt j ∈ xs) :
    200*(φ (s.pt d) - φ (s.pt a)) ≤ 100*(k : Rat)+25*c+2 := by
  induction k generalizing xs a d with
  | zero =>
    have empty := List.length_eq_zero_iff.mp len
    have dense : ∀ j, a ≤ j → j ≤ d → width b ≤ 6*internalDegree b (s.pt j) := by
      intro j lo hi
      by_cases h : 6*internalDegree b (s.pt j) < width b
      · have c := cover j lo hi (light_mem.mpr ⟨s.port j,h⟩)
        rw [empty] at c
        simp at c
      · grind
    have := span_cap f simple b big reg few (s.port d) (s.port a)
      (dense d ad (by omega)) (dense a (by omega) ad)
    grind
  | succ k ih =>
    by_cases eq : a = d
    · subst d
      have hn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
      grind
    by_cases l : s.pt a ∈ light b
    · have mem := cover a (by omega) ad l
      have rest : (xs.erase (s.pt a)).length = k := by
        rw [List.length_erase_of_mem mem]; omega
      have h := ih _ rest (a+1) d (by omega) dh (by
        intro j lo hi low
        have ne : s.pt j ≠ s.pt a := by
          intro e
          have c := congrArg s.loc e
          rw [s.place j (by omega),s.place a (by omega)] at c
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover j (by omega) hi low))
      have cut := half_step s f bc large (show a < s.h by omega)
      grind
    by_cases r : s.pt d ∈ light b
    · have mem := cover d ad (by omega) r
      have rest : (xs.erase (s.pt d)).length = k := by
        rw [List.length_erase_of_mem mem]; omega
      have h := ih _ rest a (d-1) (by omega) (by omega) (by
        intro j lo hi low
        have ne : s.pt j ≠ s.pt d := by
          intro e
          have c := congrArg s.loc e
          rw [s.place j (by omega),s.place d dh] at c
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover j lo (by omega) low))
      have cut := half_step s f bc large (show d-1 < s.h by omega)
      rw [show d-1+1=d by omega] at cut
      grind
    have dl : width b ≤ 6*internalDegree b (s.pt a) := by
      have n : ¬6*internalDegree b (s.pt a) < width b :=
        fun h => l (light_mem.mpr ⟨s.port a,h⟩)
      grind
    have dr : width b ≤ 6*internalDegree b (s.pt d) := by
      have n : ¬6*internalDegree b (s.pt d) < width b :=
        fun h => r (light_mem.mpr ⟨s.port d,h⟩)
      grind
    have h := span_cap f simple b big reg few (s.port d) (s.port a) dr dl
    have nn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
    grind


theorem arithmetic {h A R : Rat} {s : Nat}
    (big : 72 ≤ h) (many : h-3 ≤ A) (few : A ≤ 4*h)
    (size : (s:Rat) ≤ h+1)
    (deficit : 5*h*s - 3*(s:Rat)*((s:Rat)-1) ≤ 6*A)
    (range : 200*R ≤ 100*(s:Rat)+25*c+2)
    (mode : c=2 ∨ (c=4 ∧ 2*h ≤ A)) : 10*h*R ≤ 9*A := by
  have pn : 0 ≤ h := by grind
  have nn : 0 ≤ (s:Rat) := Rat.natCast_nonneg
  have a := Rat.mul_le_mul_of_nonneg_left (show (s:Rat)-1 ≤ h by grind) nn
  have coarse : (s:Rat) ≤ 12 := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < h by grind)
    grind
  have k := Rat.mul_le_mul_of_nonneg_left (show (s:Rat)-1 ≤ 11 by grind) nn
  have v := Rat.mul_le_mul_of_nonneg_right big nn
  have r := Rat.mul_le_mul_of_nonneg_left range pn
  by_cases low : s ≤ 1
  · have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr low) pn
    rcases mode with e|⟨e,_⟩ <;> subst c <;> grind
  by_cases mid : s=2
  · subst s
    rcases mode with e|⟨e,_⟩ <;> subst c <;> grind
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (show 3 ≤ s by omega)) pn
  rcases mode with e|⟨e,_⟩ <;> subst c <;> grind

end Medium

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i x y : V} {N : Nat}

/-- Middle-diameter bound for a representative of width at least 72. -/
theorem Selected.medium_radius (s : Selected g N b i) (big : 72 ≤ width b)
    (many : width b-3 ≤ missing b) (few : missing b ≤ 4*width b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    10*width b*resistance g.con x y ≤ 9*missing b := by
  obtain ⟨c,mode,cap⟩ : ∃ c : Rat, (c=2 ∨ (c=4 ∧ 2*width b ≤ missing b)) ∧
      missing b ≤ c*width b := by
    by_cases h : missing b ≤ 2*width b
    · exact ⟨2,.inl rfl,h⟩
    · exact ⟨4,.inr ⟨rfl,by grind⟩,few⟩
  obtain ⟨w⟩ := line_exists b (voltage g.con x y) s.atom
  have size : width b = (w.h:Rat) := by rw [width,w.len]; grind
  have large : 2 ≤ w.h := Rat.natCast_le_natCast.mp (by grind)
  have h := Medium.interval w (voltage_current g.con x y) s.biconnected
    (simple_edges g) large big (mode.imp_right And.left) cap (light b).length (light b) rfl
    0 w.h (by omega) (by omega) (fun _ _ _ mem => mem)
  have hi := w.mono (w.loc x) w.h (w.limit x hx)
  have lo := w.mono 0 (w.loc y) (by omega)
  rw [w.recover x hx] at hi
  rw [w.recover y hy,voltage_zero] at lo
  refine Medium.arithmetic big many few ?_ (light_deficit (simple_edges g) b) ?_ mode
  · have u := Rat.natCast_le_natCast.mpr (show (light b).length ≤ b.ports.length from List.length_filter_le _ _)
    unfold width
    grind
  · unfold resistance
    grind

#print axioms Selected.medium_radius


end Lollipop.Assembly

