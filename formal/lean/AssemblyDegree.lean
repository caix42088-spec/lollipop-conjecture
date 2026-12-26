/-
  An irreducible projection has no cut vertex. We prove this using
  arbitrary Boolean cuts of its ports. Degrees, the deficit bound
  and the range of the cycle rank follow by counting retained edges.
-/
import AssemblyDecompose
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}

/-- Cut characterization of connectivity after deleting one port. -/
def Biconnected (b : Piece E) : Prop :=
  ∀ z ∈ b.ports, ∀ cut : V → Bool,
    (∃ x ∈ b.ports, x ≠ z ∧ cut x = true) →
    (∃ y ∈ b.ports, y ≠ z ∧ cut y = false) →
    ∃ e ∈ E, b.proj e.1 ≠ z ∧ b.proj e.2 ≠ z ∧ cut (b.proj e.1) ≠ cut (b.proj e.2)

theorem no_cut (atom : Atom b) : Biconnected b := by
  intro z hz cut yes no
  obtain ⟨x,hx,nx,cx⟩ := yes
  obtain ⟨y,hy,ny,cy⟩ := no
  apply Classical.byContradiction
  intro bad
  let a : Piece E := {
    ports := b.ports.filter (fun i => i == z || cut i)
    proj := fun i => if cut (b.proj i) then b.proj i else z
    distinct := b.distinct.sublist List.filter_sublist
    port := by
      intro i
      split
      · next h => simp [h,b.port]
      · simp [hz]
    fixes := by
      intro i hi
      simp at hi
      rw [b.fixes i hi.1]
      rcases hi.2 with rfl|h <;> simp_all only [ite_true] <;> grind
    retract := by
      intro e he
      have h : ¬(b.proj e.1 ≠ z ∧ b.proj e.2 ≠ z ∧ cut (b.proj e.1) ≠ cut (b.proj e.2)) :=
        fun l => bad ⟨e,he,l⟩
      rcases b.retract e he with eq|⟨l,r⟩
      · rw [eq]; exact .inl rfl
      · split <;> split <;> grind }
  have sub : Sub a b := fun _ h => (List.mem_filter.mp h).1
  have ax : x ∈ a.ports := by simp [a,hx,cx]
  have az : z ∈ a.ports := by simp [a,hz]
  have ny' : y ∉ a.ports := by simp [a,ny,cy]
  have t := atom.2 a sub (distinct_two ax az nx)
  have small : a.ports ⊆ b.ports.erase y := by
    intro i hi
    exact (List.mem_erase_of_ne (by grind : i ≠ y)).mpr (sub hi)
  have q := a.distinct.length_le_of_subset small
  rw [List.length_erase_of_mem hy] at q
  have := atom.1
  omega

def incidentAt (b : Piece E) (i : V) (e : Edge V) :=
  (pin b i e.1 - pin b i e.2)^2

theorem neighbor (atom : Atom b) (large : 2 ≤ width b)
    {i z : V} (hi : i ∈ b.ports) (hz : z ∈ b.ports) (ne : i ≠ z) :
    ∃ e ∈ E, incidentAt b i e = 1 ∧ b.proj e.1 ≠ z ∧ b.proj e.2 ≠ z := by
  have n : 2 ≤ (b.ports.erase z).length := by
    rw [List.length_erase_of_mem hz]
    have l : 3 ≤ b.ports.length := by
      apply Rat.natCast_le_natCast.mp
      unfold width at large
      grind
    omega
  obtain ⟨y,hy,ny⟩ := another (b.distinct.erase z) n i
  have ny' : y ≠ z := by intro h; subst y; exact b.distinct.not_mem_erase hy
  obtain ⟨e,he,l,r,c⟩ := no_cut atom z hz (fun k => k == i)
    ⟨i,hi,ne,by simp⟩ ⟨y,List.erase_subset hy,ny',by simp [ny]⟩
  refine ⟨e,he,?_,l,r⟩
  unfold incidentAt pin mark
  split <;> split <;> simp_all <;> grind

omit [DecidableEq V] in
theorem one_member {A : Type} {f : A → Rat} (xs : List A) (nn : ∀ i, 0 ≤ f i)
    {i : A} (hi : i ∈ xs) : f i ≤ total xs f := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hi
  rw [e,sum_append',cons_total]
  have := (sum_ge l f (fun i _ => nn i)).1
  have := (sum_ge r f (fun i _ => nn i)).1
  grind

omit [DecidableEq V] in
theorem two_members {A : Type} {f : A → Rat} (xs : List A) (nn : ∀ i, 0 ≤ f i)
    {i j : A} (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) : f i+f j ≤ total xs f := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hi
  rw [e,sum_append',cons_total]
  have := (sum_ge l f (fun i _ => nn i)).1
  have := (sum_ge r f (fun i _ => nn i)).1
  rw [e,List.mem_append,List.mem_cons] at hj
  rcases hj with h|h|h
  · have := one_member l nn h; grind
  · grind
  · have := one_member r nn h; grind

theorem two_degree (atom : Atom b) (large : 2 ≤ width b) {i : V} (hi : i ∈ b.ports) :
    2 ≤ internalDegree b i := by
  obtain ⟨j,hj,nj⟩ := another b.distinct atom.1 i
  obtain ⟨e,he,val,_⟩ := neighbor atom large hi hj nj.symm
  have ex : ∃ z ∈ b.ports, i ≠ z ∧ (b.proj e.1 = z ∨ b.proj e.2 = z) := by
    by_cases a : b.proj e.1 = i
    · refine ⟨_,b.port e.2,?_,.inr rfl⟩
      unfold incidentAt pin mark at val
      grind
    · exact ⟨_,b.port e.1,Ne.symm a,.inl rfl⟩
  obtain ⟨z,hz,ne,mem⟩ := ex
  obtain ⟨f,hf,other,l,r⟩ := neighbor atom large hi hz ne
  have nn (a : Edge V) : 0 ≤ incidentAt b i a := square _
  have bound := two_members E nn he hf (by grind)
  rw [val,other] at bound
  change 2 ≤ total E (incidentAt b i)
  grind

theorem mark_total (xs : List V) (d : xs.Nodup) (x : V) :
    total xs (mark x) = if x ∈ xs then 1 else 0 := by
  rw [← mark_sum xs d x (fun _ => 1)]
  apply sum_congr
  intro i _
  grind

theorem pair_link (xs : List V) (nd : xs.Nodup) (b : Piece E) (e : Edge V)
    (ne : b.proj e.1 ≠ b.proj e.2) :
    pairs (fun i j => link b i j e) xs =
      (if b.proj e.1 ∈ xs then 1 else 0) * (if b.proj e.2 ∈ xs then 1 else 0) := by
  let f := fun i j => mark (b.proj e.1) i * mark (b.proj e.2) j
  have diag : ∀ i, f i i = 0 := by intro i; unfold f mark; grind
  have eq : (fun i j => link b i j e) = (fun i j => f i j + f j i) := by
    funext i j
    unfold link pin f
    grind
  rw [eq,← double_sum xs f diag]
  have row (i : V) : total xs (f i) = mark (b.proj e.1) i * total xs (mark (b.proj e.2)) :=
    total_scalar xs _ _
  have h := mark_sum xs nd (b.proj e.1) (fun _ => total xs (mark (b.proj e.2)))
  rw [sum_congr xs (fun i _ => row i),h,mark_total xs nd]
  split <;> grind

theorem zero_link (xs : List V) (nd : xs.Nodup) (b : Piece E) (e : Edge V)
    (eq : b.proj e.1 = b.proj e.2) :
    0 ≤ pairs (fun i j => link b i j e) xs := by
  have h : pairs (fun _ _ => 0) xs ≤ pairs (fun i j => link b i j e) xs := by
    apply pair_le_off xs nd
    intro i _ j _ _
    unfold link pin mark
    rw [eq]
    split <;> split <;> grind
  have := pair_constant xs 0
  grind

theorem internal_cap (simple : Simple E) (b : Piece E) (xs : List V)
    (nd : xs.Nodup) :
    total E (fun e => pairs (fun i j => link b i j e) xs) ≤ choose xs.length := by
  rw [← pairs_swap xs E (fun e i j => link b i j e)]
  have h : pairs (fun i j => total E (link b i j)) xs ≤ pairs (fun _ _ => 1) xs :=
    pair_le_off xs nd (fun i _ j _ ne => projected_simple simple b ne)
  have := pair_constant xs 1
  unfold choose
  grind

theorem rank_cap (simple : Simple E) (b : Piece E) : rank b ≤ choose (width b) := by
  have h : edgeCount b ≤ choose b.ports.length := by
    apply Rat.le_trans _ (internal_cap simple b _ b.distinct)
    apply sum_le_on
    intro e _
    unfold keeps
    split
    · next eq => exact zero_link _ b.distinct b e eq
    · next ne => rw [pair_link _ b.distinct b e ne]; simp [b.port] <;> grind
  unfold rank width choose at *
  grind

theorem deficit_degree (simple : Simple E) (b : Piece E) {i : V} (hi : i ∈ b.ports) :
    width b - (choose (width b) - rank b) ≤ internalDegree b i := by
  let xs := b.ports.erase i
  have nd := b.distinct.erase i
  have cap := internal_cap simple b xs nd
  have diff : edgeCount b - internalDegree b i ≤ choose xs.length := by
    apply Rat.le_trans _ cap
    change total E (keeps b) - total E (incidentAt b i) ≤ _
    rw [← sum_sub]
    apply sum_le_on
    intro e _
    unfold keeps
    split
    · next h =>
      have := zero_link _ nd b e h
      have nn : 0 ≤ incidentAt b i e := square _
      change _ ≤ pairs _ (b.ports.erase i)
      grind
    · next h =>
      rw [pair_link _ nd b e h]
      unfold incidentAt pin mark
      have l : b.proj e.1 ≠ i → b.proj e.1 ∈ xs :=
        fun ne => (List.mem_erase_of_ne ne).mpr (b.port _)
      have r : b.proj e.2 ≠ i → b.proj e.2 ∈ xs :=
        fun ne => (List.mem_erase_of_ne ne).mpr (b.port _)
      split <;> split <;> split <;> split <;> grind only
  have cnt : (xs.length:Rat) = width b := by
    have len : b.ports.length = xs.length + 1 := by
      unfold xs
      rw [List.length_erase_of_mem hi]
      have := List.length_pos_of_mem hi
      omega
    rw [width,len]
    grind
  rw [cnt] at diff
  unfold rank
  grind

theorem handshaking (b : Piece E) :
    total b.ports (internalDegree b) = 2*edgeCount b := by
  change total b.ports (fun i => total E (incidentAt b i)) = 2*total E (keeps b)
  rw [sum_swap _ _ (incidentAt b),← total_scalar]
  apply sum_congr
  intro e _
  unfold keeps
  split
  · next eq =>
    have t : (fun i => incidentAt b i e) = (fun _ => 0) := by
      funext i
      unfold incidentAt pin
      rw [eq]
      grind
    rw [t,sum_zero]
    grind
  · next ne =>
    have t : (fun i => incidentAt b i e) = (fun i => mark (b.proj e.1) i + mark (b.proj e.2) i) := by
      funext i
      unfold incidentAt pin mark
      split <;> split <;> grind
    rw [t,total_add _ (mark _) (mark _),mark_total _ b.distinct,mark_total _ b.distinct]
    simp [b.port] <;> grind

theorem rank_positive (atom : Atom b) (large : 2 ≤ width b) : 0 < rank b := by
  have h : total b.ports (fun _ => 2) ≤ total b.ports (internalDegree b) :=
    sum_le_on b.ports (fun i hi => two_degree atom large hi)
  rw [handshaking,sum_constant] at h
  unfold rank width
  grind

theorem degree_delta (simple : Simple E) (atom : Atom b) (large : 2 ≤ width b)
    {i : V} (hi : i ∈ b.ports) : delta b ≤ internalDegree b i := by
  have := two_degree atom large hi
  have := deficit_degree simple b hi
  rw [delta,Rat.max_def]
  split <;> grind

#print axioms Lollipop.Assembly.no_cut
#print axioms Lollipop.Assembly.rank_cap
#print axioms Lollipop.Assembly.rank_positive
#print axioms Lollipop.Assembly.degree_delta
end Lollipop.Assembly
