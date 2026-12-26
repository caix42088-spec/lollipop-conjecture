/-
  Decomposition of a connected edge list by minimal retractions.
  A subpiece fixes a subset of the ports. The remaining edges split
  among the fibres of its projection. No block-cut tree is supplied.
-/
import AssemblyTree
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E : List (Edge V)}

def Radial (b : Piece E) (r : V) := r ∈ b.ports ∧ ∀ x, b.proj x = r ∨ b.proj x = x

omit [DecidableEq V] in
theorem Sub.length {d b : Piece E} (s : Sub d b) : d.ports.length ≤ b.ports.length :=
  d.distinct.length_le_of_subset s

omit [DecidableEq V] in
theorem Sub.trans {a b c : Piece E} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun _ m => k (h m)

omit [DecidableEq V] in
theorem collapse {d b : Piece E} (s : Sub d b) {e : Edge V} (he : e ∈ E)
    (eq : b.proj e.1 = b.proj e.2) : d.proj e.1 = d.proj e.2 := by
  rcases d.retract e he with h|⟨l,r⟩
  · exact h
  · have a := b.fixes _ (s (d.port e.1))
    have c := b.fixes _ (s (d.port e.2))
    grind

theorem compose (con : Connected E) {d b : Piece E} (s : Sub d b) (x : V) :
    d.proj (b.proj x) = d.proj x := by
  let f := fun i => if d.proj (b.proj i) = d.proj i then (1:Rat) else 0
  have edge : ∀ e ∈ E, f e.1 = f e.2 := by
    intro e he
    unfold f
    rcases b.retract e he with h|⟨l,r⟩
    · rw [h,collapse s he h]
    · rw [l,r]
      simp
  obtain ⟨p,h,sub⟩ := con x (b.proj x)
  have eq := walk_equal h f (fun e he => edge e (sub e he))
  unfold f at eq
  rw [b.fixes _ (b.port x)] at eq
  split at eq <;> grind

def branch (con : Connected E) {d b : Piece E} (s : Sub d b) (i : V) (hi : i ∈ d.ports) :
    Piece E where
  ports := b.ports.filter (fun x => d.proj x == i)
  proj x := if d.proj x = i then b.proj x else i
  distinct := b.distinct.sublist List.filter_sublist
  port x := by
    split
    · next h => simp [b.port,compose con s,h]
    · simp [s hi,d.fixes i hi]
  fixes x hx := by
    simp at hx
    rw [ite_eq_left hx.2,b.fixes x hx.1]
  retract e he := by
    rcases d.retract e he with h|⟨u,v⟩
    · rw [h]
      split
      · exact b.retract e he
      · exact .inl rfl
    · have l := b.fixes _ (s (d.port e.1))
      have r := b.fixes _ (s (d.port e.2))
      grind

variable (con : Connected E) {d b : Piece E} (s : Sub d b) {i : V} (hi : i ∈ d.ports)

theorem branch_mem {x : V} : x ∈ (branch con s i hi).ports ↔ x ∈ b.ports ∧ d.proj x = i := by
  simp [branch]

theorem branch_root : i ∈ (branch con s i hi).ports :=
  (branch_mem con s hi).mpr ⟨s hi,d.fixes _ hi⟩

theorem branch_radial {r : V} (rad : Radial b r) (hr : r ∈ d.ports) :
    Radial (branch con s i hi) i := by
  refine ⟨branch_root con s hi,?_⟩
  intro x
  change (if d.proj x = i then b.proj x else i) = i ∨
    (if d.proj x = i then b.proj x else i) = x
  have := compose con s x
  have := d.fixes r hr
  have := rad.2 x
  grind

omit [DecidableEq V] in
theorem another {xs : List V} (nd : xs.Nodup) (sz : 2 ≤ xs.length) (i : V) :
    ∃ j ∈ xs, j ≠ i := by
  cases xs with
  | nil => simp at sz
  | cons x xs =>
    cases xs with
    | nil => simp at sz
    | cons y ys =>
      have ne : x ≠ y := by have := (List.nodup_cons.mp nd).1; grind
      by_cases eq : x = i
      · exact ⟨y,by simp,by grind⟩
      · exact ⟨x,by simp,eq⟩

omit [DecidableEq V] in
theorem distinct_two {xs : List V} {x y : V} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    2 ≤ xs.length := by
  cases xs with
  | nil => simp at hx
  | cons i xs =>
    cases xs with
    | nil => simp at hx hy; grind
    | cons => simp

theorem branch_smaller (big : 2 ≤ d.ports.length) :
    (branch con s i hi).ports.length < b.ports.length := by
  obtain ⟨j,hj,ne⟩ := another d.distinct big i
  have sub : (branch con s i hi).ports ⊆ b.ports.erase j := by
    intro x hx
    obtain ⟨a,c⟩ := (branch_mem con s hi).mp hx
    have h := d.fixes j hj
    exact (List.mem_erase_of_ne (by grind : x ≠ j)).mpr a
  have := (branch con s i hi).distinct.length_le_of_subset sub
  rw [List.length_erase_of_mem (s hj)] at this
  have := s.length
  omega

omit [DecidableEq V] in
theorem minimum {b : Piece E} {r : V} (hr : r ∈ b.ports) (big : 2 ≤ b.ports.length) :
    ∃ d : Piece E, Sub d b ∧ r ∈ d.ports ∧ 2 ≤ d.ports.length ∧
    ∀ a : Piece E, Sub a d → r ∈ a.ports → 2 ≤ a.ports.length → d.ports.length ≤ a.ports.length := by
  by_cases h : ∀ a : Piece E, Sub a b → r ∈ a.ports → 2 ≤ a.ports.length → b.ports.length ≤ a.ports.length
  · exact ⟨b,fun _ z => z,hr,big,h⟩
  · have ex : ∃ a : Piece E, Sub a b ∧ r ∈ a.ports ∧ 2 ≤ a.ports.length ∧ a.ports.length < b.ports.length := by
      apply Classical.byContradiction
      intro no
      exact h (fun a t u v => Nat.le_of_not_lt (fun w => no ⟨a,t,u,v,w⟩))
    obtain ⟨a,t,u,v,w⟩ := ex
    obtain ⟨d,sd,x,y,z⟩ := minimum u v
    exact ⟨d,sd.trans t,x,y,z⟩
termination_by b.ports.length

include con in
theorem atom_at {r : V} (hr : r ∈ b.ports) (big : 2 ≤ b.ports.length) :
    ∃ d : Piece E, Sub d b ∧ r ∈ d.ports ∧ Atom d := by
  obtain ⟨d,sd,h,n,minimal⟩ := minimum hr big
  refine ⟨d,sd,h,n,?_⟩
  intro a sa na
  by_cases p : r ∈ a.ports
  · exact minimal a sa p na
  · let i := a.proj r
    have hi := a.port r
    have lt := branch_smaller con sa hi na
    have sub : Sub (branch con sa i hi) d :=
      fun _ hx => ((branch_mem con sa hi).mp hx).1
    have mem : r ∈ (branch con sa i hi).ports := (branch_mem con sa hi).mpr ⟨h,rfl⟩
    have ne : r ≠ i := fun eq => p (eq.symm ▸ hi)
    have two := distinct_two mem (branch_root con sa hi) ne
    exact False.elim (Nat.not_le.mpr lt (minimal _ sub mem two))


omit [DecidableEq V] in
def reorder (d : Piece E) (xs : List V) (nd : xs.Nodup)
    (same : ∀ i, i ∈ xs ↔ i ∈ d.ports) : Piece E where
  ports := xs
  proj := d.proj
  distinct := nd
  port i := (same _).mpr (d.port i)
  fixes i h := d.fixes _ ((same i).mp h)
  retract := d.retract

include con in
theorem ordered {r : V} (hr : r ∈ b.ports) (big : 2 ≤ b.ports.length) :
    ∃ d : Piece E, ∃ is : List V, Sub d b ∧ d.ports = r::is ∧ Atom d := by
  obtain ⟨a,sa,ha,large,minimal⟩ := atom_at con hr big
  have same : ∀ i, i ∈ r::a.ports.erase r ↔ i ∈ a.ports := by
    intro i
    by_cases h : i = r
    · simp [h,ha]
    · simp [h,List.mem_erase_of_ne h]
  have nd : (r::a.ports.erase r).Nodup :=
    List.nodup_cons.mpr ⟨a.distinct.not_mem_erase,a.distinct.erase _⟩
  let d := reorder a _ nd same
  have da : Sub d a := fun i h => (same i).mp h
  have ad : Sub a d := fun i h => (same i).mpr h
  refine ⟨d,a.ports.erase r,da.trans sa,rfl,Nat.le_trans large ad.length,?_⟩
  intro e se ne
  exact Nat.le_trans da.length (minimal e (se.trans da) ne)

theorem branch_width : width (branch con s i hi) = mass b.ports d i - 1 := by
  rw [width,mass_count]
  rfl

include con s in
theorem branch_mass {r : V} (rad : Radial b r) (hr : r ∈ d.ports)
    {vs : List V} (nd : vs.Nodup) (all : ∀ x, x ∈ vs) (ne : i ≠ r) :
    mass b.ports d i = mass vs d i := by
  rw [mass_count,mass_count]
  let f := fun x => d.proj x == i
  have a : b.ports.filter f ⊆ vs.filter f := by
    intro x h
    exact List.mem_filter.mpr ⟨all x,(List.mem_filter.mp h).2⟩
  have c : vs.filter f ⊆ b.ports.filter f := by
    intro x hx
    have eq : d.proj x = i := by simpa [f] using (List.mem_filter.mp hx).2
    have k := compose con s x
    have l := d.fixes _ hr
    have := rad.2 x
    have p : b.proj x = x := by grind
    exact List.mem_filter.mpr ⟨p ▸ b.port x,(List.mem_filter.mp hx).2⟩
  have lo := (b.distinct.sublist List.filter_sublist).length_le_of_subset a
  have hi' := (nd.sublist List.filter_sublist).length_le_of_subset c
  rw [Nat.le_antisymm lo hi']

theorem branch_edge {e : Edge V} (he : e ∈ E) :
    keeps (branch con s i hi) e = mark (d.proj e.1) i * (keeps b e - keeps d e) := by
  unfold keeps mark
  simp only [branch]
  have h := d.retract e he
  have l := b.fixes _ (s (d.port e.1))
  have r := b.fixes _ (s (d.port e.2))
  grind

#print axioms Lollipop.Assembly.ordered
#print axioms Lollipop.Assembly.branch_edge
end Lollipop.Assembly
