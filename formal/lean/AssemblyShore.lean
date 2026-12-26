/-
  A vertex set missing a root in a connected graph touches at least
  as many edges as it has vertices. Peel off a boundary vertex and
  reserve its outgoing edge. Applied inside a fibre this supplies
  the bridge volume estimate with no spanning-tree assumption.
-/
import AssemblyCost
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {E : List (Edge V)}

def touch (xs : List V) (e : Edge V) : Rat :=
  if e.1 ∈ xs ∨ e.2 ∈ xs then 1 else 0

theorem boundary (con : Connected E) (xs : List V) {i x : V} (out : i ∉ xs) (mem : x ∈ xs) :
    ∃ e ∈ E, (e.1 ∈ xs ∧ e.2 ∉ xs) ∨ (e.2 ∈ xs ∧ e.1 ∉ xs) := by
  apply Classical.byContradiction
  intro no
  let f := fun y => if y ∈ xs then (1:Rat) else 0
  have along : ∀ e ∈ E, f e.1 = f e.2 := by
    intro e he
    unfold f
    split <;> split
    · rfl
    · exact False.elim (no ⟨e,he,.inl ⟨by assumption,by assumption⟩⟩)
    · exact False.elim (no ⟨e,he,.inr ⟨by assumption,by assumption⟩⟩)
    · rfl
  obtain ⟨p,h,sub⟩ := con x i
  have := walk_equal h f (fun e he => along e (sub e he))
  simp [f,mem,out] at this

theorem peel (con : Connected E) (xs : List V) (d : xs.Nodup) {i : V} (out : i ∉ xs)
    (nonempty : xs ≠ []) : ∃ y ∈ xs, total E (touch (xs.erase y)) + 1 ≤ total E (touch xs) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨e,he,c⟩ := boundary con xs out hx
  have old : touch xs e = 1 := by unfold touch; grind
  have some : ∃ y ∈ xs, touch (xs.erase y) e = 0 := by
    rcases c with h|h
    · refine ⟨e.1,h.1,?_⟩
      have l : e.1 ∉ xs.erase e.1 := d.not_mem_erase
      have r : e.2 ∉ xs.erase e.1 := fun he => h.2 (List.erase_subset he)
      simp [touch,l,r]
    · refine ⟨e.2,h.1,?_⟩
      have l : e.2 ∉ xs.erase e.2 := d.not_mem_erase
      have r : e.1 ∉ xs.erase e.2 := fun he => h.2 (List.erase_subset he)
      simp [touch,l,r]
  obtain ⟨y,hy,eq⟩ := some
  refine ⟨y,hy,?_⟩
  have mono : ∀ a, touch (xs.erase y) a ≤ touch xs a := by
    intro a
    have l : a.1 ∈ xs.erase y → a.1 ∈ xs := fun h => List.erase_subset h
    have r : a.2 ∈ xs.erase y → a.2 ∈ xs := fun h => List.erase_subset h
    unfold touch
    grind
  obtain ⟨p,q,hpq⟩ := List.mem_iff_append.mp he
  rw [hpq,sum_append',sum_append',cons_total,cons_total,eq,old]
  have := total_mono p mono
  have := total_mono q mono
  grind

theorem incident (con : Connected E) (xs : List V) (d : xs.Nodup) {i : V} (out : i ∉ xs) :
    (xs.length:Rat) ≤ total E (touch xs) := by
  by_cases h : xs = []
  · subst xs
    have z : touch ([] : List V) = fun _ => 0 := by funext e; simp [touch]
    rw [z,sum_zero]
    simp
  · obtain ⟨y,hy,le⟩ := peel con xs d out h
    have r : i ∉ xs.erase y := fun hi => out (List.erase_subset hi)
    have ih := incident con (xs.erase y) (d.erase y) r
    have len : xs.length = (xs.erase y).length + 1 := by
      rw [List.length_erase_of_mem hy]
      have := List.length_pos_of_mem hy
      omega
    rw [len]
    grind
termination_by xs.length
decreasing_by
  rw [List.length_erase_of_mem hy]
  have := List.length_pos_of_mem hy
  omega

theorem mass_count (vs : List V) (b : Piece E) (i : V) :
    mass vs b i = ((vs.filter (fun x => b.proj x == i)).length:Rat) := by
  unfold mass
  induction vs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [cons_total,ih]
    by_cases h : b.proj x = i
    · simp [h,mark] <;> grind
    · simp [h,mark] <;> grind

theorem shore (con : Connected E) {vs : List V} (nd : vs.Nodup) (all : ∀ x, x ∈ vs)
    (b : Piece E) {i j : V} (pi : i ∈ b.ports) (ne : i ≠ j)
    (one : total E (link b i j) = 1) : 2*mass vs b i-1 ≤ volume b i := by
  let ys := vs.filter (fun x => b.proj x == i)
  let xs := ys.erase i
  have d : ys.Nodup := nd.sublist List.filter_sublist
  have out : i ∉ xs := d.not_mem_erase
  have hi : i ∈ ys := by simp [ys,all,b.fixes i pi]
  have len : ys.length = xs.length + 1 := by
    unfold xs
    rw [List.length_erase_of_mem hi]
    have := List.length_pos_of_mem hi
    omega
  have count : mass vs b i = (xs.length:Rat)+1 := by
    have eq : mass vs b i = (ys.length:Rat) := mass_count vs b i
    rw [eq,len]
    grind
  have inner (x : V) (hx : x ∈ xs) : b.proj x = i ∧ x ≠ i := by
    have t : x ∈ ys := List.erase_subset hx
    simp [ys] at t
    exact ⟨t.2,by grind⟩
  have rel : total E (fun e => 2*touch xs e + link b i j e) ≤ volume b i := by
    apply sum_le_on
    intro e he
    have l := inner e.1
    have r := inner e.2
    have h := b.retract e he
    unfold touch weight link pin mark
    split
    · next t =>
      have fixed : b.proj e.1 = i ∧ b.proj e.2 = i := by
        rcases t with x|x
        · obtain ⟨a,c⟩ := l x
          exact ⟨a,by rcases h with u|u <;> grind only⟩
        · obtain ⟨a,c⟩ := r x
          exact ⟨by rcases h with u|u <;> grind only,a⟩
      rw [fixed.1,fixed.2]
      simp [ne] <;> grind
    · split <;> split <;> split <;> split <;> grind only
  rw [total_add E (fun e => 2*touch xs e) (link b i j),total_scalar E 2 (touch xs),one] at rel
  have := incident con xs (d.erase i) out
  grind

#print axioms Lollipop.Assembly.shore
end Lollipop.Assembly
