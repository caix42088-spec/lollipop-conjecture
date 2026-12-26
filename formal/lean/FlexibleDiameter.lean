import AssemblyLarge
import PathBound

namespace Lollipop.Assembly
open Network Local Graph Clip
set_option maxHeartbeats 3200000

namespace Flexible
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {φ : V → Rat}
variable {d C : Rat}

def sparse (d : Rat) (b : Piece E) (i : V) := decide (internalDegree b i < d)
def light (d : Rat) (b : Piece E) := b.ports.filter (sparse d b)
theorem light_mem {i : V} :
    i ∈ light d b ↔ i ∈ b.ports ∧ internalDegree b i < d := by
  simp [light,sparse]


theorem degree_count (b : Piece E) (i : V) : Blocks.IsCount (internalDegree b i) := by
  have h (es : List (Edge V)) : Blocks.IsCount (total es (incidentAt b i)) := by
    induction es with
    | nil => exact Blocks.zero_count
    | cons e es ih =>
      rw [cons_total]
      apply Blocks.add_count _ ih
      by_cases eq : b.proj e.1 = i
      · by_cases q : b.proj e.2 = i
        · exact ⟨0,by unfold incidentAt pin mark; grind⟩
        · exact ⟨1,by unfold incidentAt pin mark; grind⟩
      · by_cases q : b.proj e.2 = i
        · exact ⟨1,by unfold incidentAt pin mark; grind⟩
        · exact ⟨0,by unfold incidentAt pin mark; grind⟩
  exact h E

theorem subset_bound (simple : Simple E) (b : Piece E)
    {xs ys : List V} (splitP : b.ports.Perm (xs++ys)) :
    edgeCount b ≤ choose ys.length + total xs (internalDegree b) := by
  have nd := splitP.nodup_iff.mp b.distinct
  have hn : ys.Nodup := nd.sublist (List.sublist_append_right xs ys)
  have either (i : V) (h : i ∈ b.ports) : i ∈ xs ∨ i ∈ ys :=
    List.mem_append.mp (splitP.mem_iff.mp h)
  have edge (e : Edge V) :
      keeps b e ≤ pairs (fun i j => link b i j e) ys +
        total xs (fun i => incidentAt b i e) := by
    have nn (i : V) : 0 ≤ incidentAt b i e := square _
    have nonneg := (sum_ge xs (fun i => incidentAt b i e) (fun i _ => nn i)).1
    unfold keeps
    split
    next eq =>
      have := zero_link _ hn b e eq
      grind
    next ne =>
      rw [pair_link _ hn b e ne]
      have a := either _ (b.port e.1)
      have c := either _ (b.port e.2)
      have bound : ∀ i ∈ xs, (b.proj e.1 = i ∨ b.proj e.2 = i) →
          1 ≤ total xs (fun j => incidentAt b j e) := by
        intro i hi eq
        have h := one_member xs nn hi
        have val : incidentAt b i e = 1 := by
          unfold incidentAt pin mark
          split <;> split <;> grind
        rwa [val] at h
      split <;> split <;> grind
  have le := sum_le_on E (fun e _ => edge e)
  rw [total_add E (fun e => pairs (fun i j => link b i j e) ys)
      (fun e => total xs (fun i => incidentAt b i e)),
    sum_swap E xs (fun e i => incidentAt b i e)] at le
  have cap := internal_cap simple b ys hn
  change total E (keeps b) ≤ choose ys.length +
    total xs (fun i => total E (incidentAt b i))
  grind


theorem count_cut (simple : Simple E) (b : Piece E) {k d : Nat}
    (few : 2*missing b < ((k:Rat)+1)*(2*(width b+1-d)-k)) :
    (light (d:Rat) b).length ≤ k := by
  apply Classical.byContradiction
  intro no
  let xs := (light (d:Rat) b).take (k+1)
  have len : xs.length=k+1 :=
    List.length_take_of_le (by omega)
  have sub : xs.Sublist b.ports :=
    (List.take_sublist _ _).trans List.filter_sublist
  obtain ⟨ys,perm⟩ := split_sublist (b.distinct.sublist sub) sub.subset
  have p := perm.length_eq
  rw [List.length_append,len] at p
  have size := congrArg (fun i : Nat => (i:Rat)) p
  have deg : total xs (internalDegree b) ≤ total xs (fun _ => (d:Rat)-1) := by
    apply sum_le_on
    intro i hi
    have lt := (light_mem.mp (List.mem_of_mem_take hi : i ∈ light (d:Rat) b)).2
    obtain ⟨n,e⟩ := degree_count b i
    rw [e] at lt ⊢
    have le := Rat.natCast_le_natCast.mpr
      (show n+1 ≤ d from Rat.natCast_lt_natCast.mp lt)
    grind
  rw [sum_constant,len] at deg
  have cap := subset_bound simple b perm
  have sz : (ys.length:Rat) = (b.ports.length:Rat)-((k:Rat)+1) := by grind
  rw [sz] at cap
  unfold missing choose rank width at *
  grind

theorem span_cap {x y : V} (f : UnitCurrent E x y φ) (simple : Simple E)
    (b : Piece E) (big : 2 ≤ width b) (dn : 0 ≤ d) (cn : 0 ≤ C)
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
  have pn : 3 ≤ p := by unfold p; unfold width at big; grind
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
    (big : 2 ≤ width b) (dn : 0 ≤ d) (cn : 0 ≤ C)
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


end Flexible

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i x y : V} {N : Nat}

/-- A degree threshold and the maximum number of vertices below that
    threshold may be chosen independently for every width and deficit. -/
theorem Selected.flex (s : Selected g N b i) {k d : Nat}
    (few : 2*missing b < ((k:Rat)+1)*(2*(width b+1-d)-k))
    (pos : 0 < (d:Rat)*(width b+1)-2*missing b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    let Y : Rat := (d:Rat)*(width b+1)-2*missing b
    4*Y*resistance g.con x y ≤ 8*(width b+2)+min (2*(k:Rat)) ((k:Rat)+2)*Y := by
  let Y := (d:Rat)*(width b+1)-2*missing b
  let C := 2*(width b+2)/Y
  have big := s.large
  have eq : C*Y = 2*(width b+2) := Rat.div_mul_cancel (by unfold Y; grind)
  have cn : 0 ≤ C := by apply Rat.le_of_mul_le_mul_right _ (show 0 < Y from pos); grind
  have count := Rat.natCast_le_natCast.mpr (Flexible.count_cut (simple_edges g) b few)
  obtain ⟨w⟩ := line_exists b (voltage g.con x y) s.atom
  have size : width b = (w.h:Rat) := by rw [width,w.len]; grind
  have large : 2 ≤ w.h := Rat.natCast_le_natCast.mp (by grind)
  have h := Flexible.interval w (voltage_current g.con x y) s.biconnected
    (simple_edges g) large big Rat.natCast_nonneg cn pos (by unfold Y at eq; grind)
    (Flexible.light (d:Rat) b).length (Flexible.light (d:Rat) b) rfl
    0 w.h (by omega) (by omega) (fun _ _ _ mem => mem)
  have ex := (Flexible.extra_range w (voltage_current g.con x y) s.biconnected large
    0 w.h (by omega) (by omega)).2
  have hi := w.mono (w.loc x) w.h (w.limit x hx)
  have lo := w.mono 0 (w.loc y) (by omega)
  rw [w.recover x hx] at hi
  rw [w.recover y hy,voltage_zero] at lo
  have t : 4*resistance g.con x y ≤ min (2*(k:Rat)) ((k:Rat)+2)+4*C := by
    unfold resistance
    rw [Rat.min_def]; split <;> grind
  have z := Rat.mul_le_mul_of_nonneg_right t (show 0 ≤ Y from Rat.le_of_lt pos)
  dsimp only
  unfold Y at z eq
  grind

#print axioms Selected.flex


end Lollipop.Assembly

