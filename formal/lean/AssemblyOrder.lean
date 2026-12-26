/-
  Voltage order on the ports. The list is sorted without deleting
  ties. Indices less than the current cut form its lower shore.
-/
import AssemblyDegree
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 1800000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {φ : V → Rat}

structure Line (b : Piece E) (φ : V → Rat) where
  h : Nat
  len : b.ports.length = h + 1
  loc : V → Nat
  pt : Nat → V
  port : ∀ i, pt i ∈ b.ports
  limit : ∀ x ∈ b.ports, loc x ≤ h
  place : ∀ i, i ≤ h → loc (pt i) = i
  recover : ∀ x ∈ b.ports, pt (loc x) = x
  mono : ∀ i j, i ≤ j → φ (pt i) ≤ φ (pt j)
  last : pt (h+1) = pt h

theorem line_exists [DecidableEq V] (b : Piece E) (φ : V → Rat) (atom : Atom b) :
    Nonempty (Line b φ) := by
  let cmp := fun i j => decide (φ i ≤ φ j)
  let xs := b.ports.mergeSort cmp
  have perm : xs.Perm b.ports := List.mergeSort_perm _ _
  have nd := perm.nodup_iff.mpr b.distinct
  have sort : xs.Pairwise (fun i j => cmp i j = true) := by
    apply List.pairwise_mergeSort
    · intro x y z
      simp [cmp]
      grind
    · intro x y
      simp [cmp]
      grind
  let h := xs.length-1
  have n : xs.length = h+1 := by
    have := atom.1
    have := perm.length_eq
    unfold h
    omega
  let pt := fun i => xs[min i h]'(by omega)
  refine ⟨⟨h,perm.length_eq.symm.trans n,(fun x => xs.idxOf x),pt,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact perm.mem_iff.mp (List.getElem_mem _)
  · intro x hx
    have := List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr hx)
    omega
  · intro i hi
    have il : i < xs.length := by omega
    have q : pt i = xs[i] := by simp [pt,Nat.min_eq_left hi]
    rw [q]
    have lt := List.idxOf_lt_length_iff.mpr (List.getElem_mem il)
    have eq := List.getElem_idxOf lt
    have distinct := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
    by_cases k : xs.idxOf xs[i] < i
    · exact False.elim (distinct _ _ lt il k eq)
    by_cases l : i < xs.idxOf xs[i]
    · exact False.elim (distinct _ _ il lt l eq.symm)
    omega
  · intro x hx
    have lt := List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr hx)
    have le : xs.idxOf x ≤ h := by omega
    simp [pt,Nat.min_eq_left le,List.getElem_idxOf lt]
  · intro i j le
    by_cases eq : min i h = min j h
    · unfold pt; simp [eq]
    · have lt : min i h < min j h := by omega
      have ord := List.pairwise_iff_getElem.mp sort _ _ (by omega) (by omega) lt
      exact of_decide_eq_true ord
  · simp [pt]

variable (s : Line b φ)

def low (k : Nat) (x : V) := decide (s.loc x ≤ k)
def crosses (k : Nat) (e : Edge V) : Rat :=
  if low s k (b.proj e.1) = low s k (b.proj e.2) then 0 else 1

variable [DecidableEq V]

def avoid (k : Nat) (z : V) (e : Edge V) : Rat :=
  if b.proj e.1 = z ∨ b.proj e.2 = z then 0 else crosses s k e

theorem left_count {k : Nat} (hk : k < s.h) (pos : 0 < k) (bc : Biconnected b) :
    1 ≤ total E (avoid s k (s.pt k)) := by
  have a := s.place 0 (by omega)
  have c := s.place k (by omega)
  have d := s.place (k+1) (by omega)
  obtain ⟨e,he,l,r,h⟩ := bc _ (s.port k) (low s k)
    ⟨_,s.port 0,by grind,by simp [low,a]⟩
    ⟨_,s.port (k+1),by grind,by simp [low,d]⟩
  have nn (e : Edge V) : 0 ≤ avoid s k (s.pt k) e := by
    unfold avoid crosses
    split <;> try split
    all_goals grind
  have := one_member E nn he
  rw [show avoid s k (s.pt k) e = 1 by simp [avoid,crosses,l,r,h]] at this
  exact this

theorem right_count {k : Nat} (hk : k+1 < s.h) (bc : Biconnected b) :
    1 ≤ total E (avoid s k (s.pt (k+1))) := by
  have a := s.place k (by omega)
  have c := s.place (k+1) (by omega)
  have d := s.place s.h (by omega)
  obtain ⟨e,he,l,r,h⟩ := bc _ (s.port (k+1)) (low s k)
    ⟨_,s.port k,by grind,by simp [low,a]⟩
    ⟨_,s.port s.h,by grind,by simp [low,d]; omega⟩
  have nn (e : Edge V) : 0 ≤ avoid s k (s.pt (k+1)) e := by
    unfold avoid crosses
    split <;> try split
    all_goals grind
  have := one_member E nn he
  rw [show avoid s k (s.pt (k+1)) e = 1 by simp [avoid,crosses,l,r,h]] at this
  exact this

omit [DecidableEq V] in
theorem two_cross {k : Nat} (hk : k < s.h) (large : 2 ≤ s.h) (bc : Biconnected b) :
    2 ≤ total E (crosses s k) := by
  have a := s.place 0 (by omega)
  have c := s.place 1 (by omega)
  have d := s.place s.h (by omega)
  have u : low s k (s.pt 0) = true := by simp [low,a]
  have v : low s k (s.pt s.h) = false := by simp [low,d,hk]
  obtain ⟨e,he,_,_,h⟩ := bc _ (s.port 1) (low s k)
    ⟨_,s.port 0,by grind,u⟩ ⟨_,s.port s.h,by grind,v⟩
  have z : ∃ x ∈ b.ports, x ≠ b.proj e.1 ∧ x ≠ b.proj e.2 := by
    by_cases l : s.pt 0 ≠ b.proj e.1 ∧ s.pt 0 ≠ b.proj e.2
    · exact ⟨_,s.port 0,l⟩
    by_cases r : s.pt 1 ≠ b.proj e.1 ∧ s.pt 1 ≠ b.proj e.2
    · exact ⟨_,s.port 1,r⟩
    · exact ⟨_,s.port s.h,by grind⟩
  obtain ⟨x,hx,lx,rx⟩ := z
  have find : ∃ f ∈ E, f ≠ e ∧ low s k (b.proj f.1) ≠ low s k (b.proj f.2) := by
    by_cases t : low s k x = true
    · have y : ∃ y ∈ b.ports, low s k y = true ∧ (y = b.proj e.1 ∨ y = b.proj e.2) := by
        cases h' : low s k (b.proj e.1)
        · exact ⟨_,b.port e.2,by grind,.inr rfl⟩
        · exact ⟨_,b.port e.1,h',.inl rfl⟩
      obtain ⟨y,hy,ty,ey⟩ := y
      obtain ⟨f,hf,l,r,hf'⟩ := bc y hy (low s k) ⟨x,hx,by grind,t⟩ ⟨_,s.port s.h,by grind,v⟩
      exact ⟨f,hf,by grind,hf'⟩
    · have y : ∃ y ∈ b.ports, low s k y = false ∧ (y = b.proj e.1 ∨ y = b.proj e.2) := by
        cases h' : low s k (b.proj e.1)
        · exact ⟨_,b.port e.1,h',.inl rfl⟩
        · exact ⟨_,b.port e.2,by grind,.inr rfl⟩
      obtain ⟨y,hy,ty,ey⟩ := y
      obtain ⟨f,hf,l,r,hf'⟩ := bc y hy (low s k) ⟨_,s.port 0,by grind,u⟩ ⟨x,hx,by grind,by grind⟩
      exact ⟨f,hf,by grind,hf'⟩
  obtain ⟨f,hf,ne,g⟩ := find
  have nn (j : Edge V) : 0 ≤ crosses s k j := by unfold crosses; split <;> grind
  have w := two_members E nn hf he ne
  rw [show crosses s k e = 1 by simp [crosses,h],show crosses s k f = 1 by simp [crosses,g]] at w
  grind

#print axioms Lollipop.Assembly.line_exists
#print axioms Lollipop.Assembly.two_cross
end Lollipop.Assembly
