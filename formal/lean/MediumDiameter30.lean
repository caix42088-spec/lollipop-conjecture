import AssemblyLarge

namespace Lollipop.Assembly
open Network Local Graph Clip
set_option maxHeartbeats 3200000

namespace Medium30
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {φ : V → Rat}
variable {d C : Rat}

def sparse (d : Rat) (b : Piece E) (i : V) := decide (internalDegree b i < d)
def light (d : Rat) (b : Piece E) := b.ports.filter (sparse d b)
def heavy (d : Rat) (b : Piece E) := b.ports.filter (fun i => !sparse d b i)

theorem light_mem {i : V} :
    i ∈ light d b ↔ i ∈ b.ports ∧ internalDegree b i < d := by
  simp [light,sparse]

theorem either_shore (b : Piece E) {i : V} (h : i ∈ b.ports) :
    i ∈ light d b ∨ i ∈ heavy d b := by
  cases e : sparse d b i <;> simp [light,heavy,e,h]

theorem cost_light (b : Piece E) (e : Edge V) :
    keeps b e ≤ pairs (fun i j => link b i j e) (heavy d b) +
      total (light d b) (fun i => incidentAt b i e) := by
  have nd : (heavy d b).Nodup := b.distinct.sublist List.filter_sublist
  have nn (i : V) : 0 ≤ incidentAt b i e := square _
  have nonneg := (sum_ge (light d b) (fun i => incidentAt b i e) (fun i _ => nn i)).1
  unfold keeps
  split
  next eq =>
    have := zero_link _ nd b e eq
    grind
  next ne =>
    rw [pair_link _ nd b e ne]
    have a := either_shore (d:=d) b (b.port e.1)
    have c := either_shore (d:=d) b (b.port e.2)
    have bound : ∀ i ∈ light d b, (b.proj e.1 = i ∨ b.proj e.2 = i) →
        1 ≤ total (light d b) (fun j => incidentAt b j e) := by
      intro i hi eq
      have h := one_member (light d b) nn hi
      have val : incidentAt b i e = 1 := by
        unfold incidentAt pin mark
        split <;> split <;> grind
      rwa [val] at h
    split <;> split <;> grind

theorem light_cap (simple : Simple E) (b : Piece E) :
    edgeCount b ≤ choose (heavy d b).length + total (light d b) (internalDegree b) := by
  have le := sum_le_on E (fun e _ => cost_light (d:=d) b e)
  rw [total_add E (fun e => pairs (fun i j => link b i j e) (heavy d b))
      (fun e => total (light d b) (fun i => incidentAt b i e)),
    sum_swap E (light d b) (fun e i => incidentAt b i e)] at le
  have cap := internal_cap simple b (heavy d b) (b.distinct.sublist List.filter_sublist)
  change total E (keeps b) ≤ choose (heavy d b).length +
    total (light d b) (fun i => total E (incidentAt b i))
  grind

omit [DecidableEq V] in
theorem count_split (xs : List V) (f : V → Bool) :
    (xs.filter f).length + (xs.filter (fun i => !f i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

theorem light_deficit (simple : Simple E) (b : Piece E) :
    let s : Rat := (light d b).length
    2 * (width b-d) * s - s * (s-1) ≤ 2 * missing b := by
  have len : (light d b).length + (heavy d b).length = b.ports.length :=
    count_split b.ports (sparse d b)
  have c := congrArg (fun k : Nat => (k : Rat)) len
  have deg : total (light d b) (fun i => internalDegree b i) ≤
      total (light d b) (fun _ => d) := by
    apply sum_le_on
    intro i hi
    exact Rat.le_of_lt (light_mem.mp hi).2
  rw [sum_constant] at deg
  have cap := light_cap (d:=d) simple b
  have sz : ((heavy d b).length : Rat) = (b.ports.length : Rat) - (light d b).length := by grind
  rw [sz] at cap
  dsimp only
  unfold missing choose rank width at *
  grind

theorem span_cap {x y : V} (f : UnitCurrent E x y φ) (simple : Simple E)
    (b : Piece E) (big : 30 ≤ width b) (dn : 0 ≤ d) (cn : 0 ≤ C)
    (posD : 0 < d*(width b+1)-2*missing b)
    (capD : 2*(width b+2) ≤ C*(d*(width b+1)-2*missing b))
    {u v : V} (hu : u ∈ b.ports) (hv : v ∈ b.ports)
    (du : d ≤ internalDegree b u) (dv : d ≤ internalDegree b v) :
    φ u - φ v ≤ C := by
  by_cases ord : φ v ≤ φ u
  case neg => grind
  let D := φ u - φ v
  let w := fun i => clip (φ v) (φ u) (φ i)
  let p : Rat := b.ports.length
  let μ := total b.ports w / p
  let z := fun i => w i - μ
  have pn : 31 ≤ p := by unfold p; unfold width at big; grind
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
  have first : d*z u ≤ 1 + P := by
    by_cases h : 0 ≤ z u
    · have := Rat.mul_le_mul_of_nonneg_left (show d ≤ internalDegree b u by grind) h
      grind
    · have := Rat.mul_nonneg dn (show 0 ≤ -z u by grind); grind
  have second : d*(-z v) ≤ 1 + P := by
    by_cases h : 0 ≤ -z v
    · have := Rat.mul_le_mul_of_nonneg_left (show d ≤ internalDegree b v by grind) h
      grind
    · have := Rat.mul_nonneg dn (show 0 ≤ z v by grind); grind
  have ep : width b = p-1 := rfl
  have main : d*D ≤ 2+2*P := by rw [← diff]; grind
  have mul := Rat.mul_le_mul_of_nonneg_left main (show 0 ≤ p by grind)
  change D ≤ C
  apply Rat.le_of_mul_le_mul_right _ posD
  unfold missing at capD ⊢
  rw [ep] at cap capD ⊢
  grind

theorem bounds (s : Line b φ) {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (large : 2 ≤ s.h) (j : Nat) (js : j ≤ s.h) :
    0 ≤ before s j ∧ 0 ≤ gap s j ∧ 2*before s j ≤ 1 ∧ 2*gap s j ≤ 1 := by
  refine ⟨prev_nonneg _ _,gap_nonneg _ _,?_,?_⟩
  · by_cases z : j=0
    · subst j; simp [before] <;> grind
    have h := half_step s f bc large (show j-1 < s.h by omega)
    rw [show j-1+1=j by omega] at h
    exact h
  · by_cases z : j=s.h
    · subst j; simp [gap,level,s.last] <;> grind
    exact half_step s f bc large (show j < s.h by omega)

def extra (s : Line b φ) (a j : Nat) :=
  1 + (gap s a - before s a) + (before s j - gap s j)

theorem extra_range (s : Line b φ) {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (large : 2 ≤ s.h) (a j : Nat) (aj : a ≤ j) (jh : j ≤ s.h) :
    0 ≤ extra s a j ∧ extra s a j ≤ 2 := by
  obtain ⟨_,_,_,_⟩ := bounds s f bc large a (by omega)
  obtain ⟨_,_,_,_⟩ := bounds s f bc large j jh
  unfold extra
  grind

theorem interval (s : Line b φ) {x y : V} (f : UnitCurrent E x y φ)
    (bc : Biconnected b) (simple : Simple E) (large : 2 ≤ s.h)
    (big : 30 ≤ width b) (dn : 0 ≤ d) (cn : 0 ≤ C)
    (posD : 0 < d*(width b+1)-2*missing b)
    (capD : 2*(width b+2) ≤ C*(d*(width b+1)-2*missing b))
    (k : Nat) (xs : List V) (len : xs.length = k)
    (a jmax : Nat) (ad : a ≤ jmax) (dh : jmax ≤ s.h)
    (cover : ∀ j, a ≤ j → j ≤ jmax → s.pt j ∈ light d b → s.pt j ∈ xs) :
    2*(φ (s.pt jmax) - φ (s.pt a)) ≤ (k : Rat)+2*C ∧
    4*(φ (s.pt jmax) - φ (s.pt a)) ≤ (k : Rat)+extra s a jmax+4*C := by
  induction k generalizing xs a jmax with
  | zero =>
    have ex := (extra_range s f bc large a jmax ad dh).1
    have empty := List.length_eq_zero_iff.mp len
    have dense : ∀ j, a ≤ j → j ≤ jmax → d ≤ internalDegree b (s.pt j) := by
      intro j lo hi
      by_cases h : internalDegree b (s.pt j) < d
      · have c := cover j lo hi (light_mem.mpr ⟨s.port j,h⟩)
        rw [empty] at c
        simp at c
      · grind
    have := span_cap f simple b big dn cn posD capD (s.port jmax) (s.port a)
      (dense jmax ad (by omega)) (dense a (by omega) ad)
    grind
  | succ k ih =>
    have ex := (extra_range s f bc large a jmax ad dh).1
    by_cases eq : a = jmax
    · subst jmax
      have hn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
      grind
    by_cases l : s.pt a ∈ light d b
    · have mem := cover a (by omega) ad l
      have rest : (xs.erase (s.pt a)).length = k := by
        rw [List.length_erase_of_mem mem]; omega
      have h := ih _ rest (a+1) jmax (by omega) dh (by
        intro j lo hi low
        have ne : s.pt j ≠ s.pt a := by
          intro e
          have c := congrArg s.loc e
          rw [s.place j (by omega),s.place a (by omega)] at c
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover j (by omega) hi low))
      have cut := half_step s f bc large (show a < s.h by omega)
      have cu := cut_budget s f bc large (show a < s.h by omega)
      have z : extra s (a+1) jmax + 4*(φ (s.pt (a+1)) - φ (s.pt a)) ≤
          1+extra s a jmax := by
        unfold extra gap before level at *
        simp only [Nat.add_sub_cancel] at *
        grind
      grind
    by_cases r : s.pt jmax ∈ light d b
    · have mem := cover jmax ad (by omega) r
      have rest : (xs.erase (s.pt jmax)).length = k := by
        rw [List.length_erase_of_mem mem]; omega
      have h := ih _ rest a (jmax-1) (by omega) (by omega) (by
        intro j lo hi low
        have ne : s.pt j ≠ s.pt jmax := by
          intro e
          have c := congrArg s.loc e
          rw [s.place j (by omega),s.place jmax dh] at c
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover j lo (by omega) low))
      have cut := half_step s f bc large (show jmax-1 < s.h by omega)
      have cu := cut_budget s f bc large (show jmax-1 < s.h by omega)
      rw [show jmax-1+1=jmax by omega] at cut cu
      have z : extra s a (jmax-1) + 4*(φ (s.pt jmax) - φ (s.pt (jmax-1))) ≤
          1+extra s a jmax := by
        unfold extra gap before level at *
        rw [show jmax-1+1=jmax by omega] at cu ⊢
        grind
      grind
    have dl : d ≤ internalDegree b (s.pt a) := by
      have n : ¬internalDegree b (s.pt a) < d :=
        fun h => l (light_mem.mpr ⟨s.port a,h⟩)
      grind
    have dr : d ≤ internalDegree b (s.pt jmax) := by
      have n : ¬internalDegree b (s.pt jmax) < d :=
        fun h => r (light_mem.mpr ⟨s.port jmax,h⟩)
      grind
    have h := span_cap f simple b big dn cn posD capD (s.port jmax) (s.port a) dr dl
    have nn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
    grind


/-- At a degree cutoff d, at most k low vertices suffice if the missing
    edges cannot pay for k+1 of them. The second condition makes the
    quadratic deficit increasing relative to this test point. -/
theorem count_cap {h A k s : Rat} (size : s ≤ h+1)
    (bound : 2*(h-d)*s-s*(s-1) ≤ 2*A)
    (low : 2*A < 2*(h-d)*k-k*(k-1)) (fit : k+2*d ≤ h) : s < k := by
  by_cases ok : s < k
  · exact ok
  have z := Rat.mul_nonneg (show 0 ≤ s-k by grind)
    (show 0 ≤ 2*(h-d)+1-s-k by grind)
  grind

def Setting (h A d C : Rat) (k : Nat) :=
  0 ≤ d ∧ 0 ≤ C ∧ 0 < d*(h+1)-2*A ∧ 2*(h+2) ≤ C*(d*(h+1)-2*A) ∧
  2*A < 2*(h-d)*((k:Rat)+1)-((k:Rat)+1)*k ∧ (k:Rat)+1+2*d ≤ h ∧
  (5*h*((k:Rat)+2*C) ≤ 9*A ∨ 10*h*((k:Rat)+2+4*C) ≤ 36*A)

theorem select {h A : Rat} (big : 30 ≤ h) (many : h-3 ≤ A) (few : A ≤ 4*h) :
    ∃ d C : Rat, ∃ k : Nat, Setting h A d C k := by
  unfold Setting
  by_cases f : 10*A ≤ 11*h
  · exact ⟨9,305/1000,1,by grind⟩
  by_cases g : 5*A ≤ 7*h
  · exact ⟨8,4/10,1,by grind⟩
  by_cases i : 2*A ≤ 3*h
  · exact ⟨11,26/100,2,by grind⟩
  by_cases j : 5*A < 9*h
  · exact ⟨11,28/100,2,by grind⟩
  by_cases l : 3*A < 7*h
  · exact ⟨11,33/100,3,by grind⟩
  by_cases q : 6*A < 17*h
  · exact ⟨11,4/10,4,by grind⟩
  by_cases u : 10*A < 33*h
  · exact ⟨11,7/10,5,by grind⟩
  exact ⟨11,7/10,7,by grind⟩

theorem apply_setting {h A R d C : Rat} {s k : Nat} (big : 30 ≤ h)
    (mode : Setting h A d C k) (size : (s:Rat) ≤ h+1)
    (deficit : 2*(h-d)*s - (s:Rat)*((s:Rat)-1) ≤ 2*A)
    (chain : 2*R ≤ (s:Rat)+2*C ∧ 4*R ≤ (s:Rat)+2+4*C) :
    10*h*R ≤ 9*A := by
  obtain ⟨_,_,_,_,lo,fit,win⟩ := mode
  have lt : s < k+1 := Rat.natCast_lt_natCast.mp (by
    rw [show ((k+1:Nat):Rat) = (k:Rat)+1 by grind]
    apply count_cap size deficit _ fit
    grind)
  have u := Rat.natCast_le_natCast.mpr (show s ≤ k by omega)
  have nn : 0 ≤ h := by grind
  have t := Rat.mul_le_mul_of_nonneg_left u nn
  have a := Rat.mul_le_mul_of_nonneg_left chain.1 nn
  have b := Rat.mul_le_mul_of_nonneg_left chain.2 nn
  grind

end Medium30

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i x y : V} {N : Nat}

/-- Down to width 30, the consecutive-cut inequalities improve the
    contribution of s low vertices from s/2 to min(s/2,(s+2)/4). -/
theorem Selected.medium_radius30 (s : Selected g N b i) (big : 30 ≤ width b)
    (many : width b-3 ≤ missing b) (few : missing b ≤ 4*width b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    10*width b*resistance g.con x y ≤ 9*missing b := by
  obtain ⟨d,C,k,mode⟩ := Medium30.select big many few
  obtain ⟨w⟩ := line_exists b (voltage g.con x y) s.atom
  have size : width b = (w.h:Rat) := by rw [width,w.len]; grind
  have large : 2 ≤ w.h := Rat.natCast_le_natCast.mp (by grind)
  have h := Medium30.interval w (voltage_current g.con x y) s.biconnected
    (simple_edges g) large big mode.1 mode.2.1 mode.2.2.1 mode.2.2.2.1
    (Medium30.light d b).length (Medium30.light d b) rfl
    0 w.h (by omega) (by omega) (fun _ _ _ mem => mem)
  have ex := (Medium30.extra_range w (voltage_current g.con x y) s.biconnected large
    0 w.h (by omega) (by omega)).2
  have hi := w.mono (w.loc x) w.h (w.limit x hx)
  have lo := w.mono 0 (w.loc y) (by omega)
  rw [w.recover x hx] at hi
  rw [w.recover y hy,voltage_zero] at lo
  refine Medium30.apply_setting big mode ?_
    (Medium30.light_deficit (d:=d) (simple_edges g) b) ?_
  · have u := Rat.natCast_le_natCast.mpr
      (show (Medium30.light d b).length ≤ b.ports.length from List.length_filter_le _ _)
    unfold width
    grind
  · unfold resistance
    grind

#print axioms Selected.medium_radius30


end Lollipop.Assembly

