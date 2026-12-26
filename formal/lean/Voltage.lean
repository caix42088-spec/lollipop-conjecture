import AssemblyFoster
/- A capped-variation argument for the first diameter inequality in (11).
   No choice of a shortest cycle or assertion about its chords is used. -/
namespace Lollipop.Assembly.Variation
open Network Local
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}
variable {φ : V → Rat} (s : Line b φ) {x y : V}
set_option maxHeartbeats 3000000
def up (z : Rat) := min 1 (max 0 (2*z))
theorem up_pos (z : Rat) : 0 ≤ up z := by
  unfold up; rw [Rat.min_def,Rat.max_def];grind
theorem up_full {z : Rat} (h : 1 ≤ 2*z) : up z = 1 := by
  unfold up; rw [Rat.min_def,Rat.max_def];grind
theorem up_low {z : Rat} (h : 2*z ≤ 1) : 2*z ≤ up z := by
  unfold up; rw [Rat.min_def,Rat.max_def];grind
theorem up_neg {z : Rat} (h : z ≤ 0) : up z = 0 := by
  unfold up; rw [Rat.min_def,Rat.max_def];grind
theorem up_bound {z : Rat} (h : 0 ≤ z) : up z ≤ 1 ∧ up z ≤ 2*z := by
  unfold up; rw [Rat.min_def,Rat.max_def];grind

/-- Pair consecutive cut inequalities, with the alternating endpoint chosen
    to avoid losing a half unit at the initial vertex. -/
theorem two_step (f : UnitCurrent E x y φ) (bc : Biconnected b) (large : 2 ≤ s.h)
    (k : Nat) (fit : k ≤ s.h) :
    4*(level s k-level s 0) ≤ (k:Rat)+2*before s k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [before];grind
    | 1 =>
      have a := cut_budget s f bc large (k:=0) (by omega)
      have t := gap_nonneg s 1
      unfold gap before at *
      simp at *
      grind
    | k+2 =>
      have a := cut_budget s f bc large (k:=k) (by omega)
      have u := ih k (by omega) (by omega)
      unfold gap before at *
      rw [show k+2-1=k+1 by omega]
      grind

def part (f : V → Rat) (k : Nat) :=
  total b.ports (fun z => if s.loc z < k then f z else 0)
theorem next (f : V → Rat) (k : Nat) (fit : k ≤ s.h) :
    part s f (k+1) = part s f k + f (s.pt k) := by
  have eq (i : V) (hi : i ∈ b.ports) :
      (if s.loc i < k+1 then f i else 0) =
      (if s.loc i < k then f i else 0)+mark (s.pt k) i*f i := by
    have a := s.recover i hi
    have c := s.place k fit
    by_cases e : s.loc i = k
    · have t : i = s.pt k := by rw [← e]; exact a.symm
      simp [mark,t,c] <;> grind
    · have t : i ≠ s.pt k := by intro h;exact e (by rw [h,c])
      simp [mark,Ne.symm t]
      grind
  unfold part
  rw [sum_congr _ eq,total_add _ (fun z => if s.loc z < k then f z else 0)
    (fun z => mark (s.pt k) z*f z),mark_sum _ b.distinct _ f,ite_eq_left (s.port _)]

omit [DecidableEq V] in
theorem bounded (f : V → Rat) (h : ∀ z, 0 ≤ f z) (k : Nat) :
    part s f k ≤ total b.ports f := by
  apply sum_le_on
  intro i _
  split
  · exact Rat.le_refl
  · exact h i

theorem saturated (f : V → Rat) (k : Nat) (fit : k ≤ s.h)
    (u : ∀ i < k, f (s.pt i) = 1) : part s f k = (k:Rat) := by
  induction k with
  | zero => simp [part,sum_zero]
  | succ k ih =>
    rw [next s _ _ (by omega),u k (by omega),ih (by omega) (fun i h => u i (by omega))]
    grind

omit [DecidableEq V] in
theorem earliest (P : Nat → Prop) (l : Nat) (pl : P l) :
    ∃ k ≤ l, P k ∧ ∀ i < k, ¬ P i := by
  classical
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases e : ∃ i < l, P i
    · obtain ⟨j,hj,v⟩ := e
      obtain ⟨k,t,w⟩ := ih j hj v
      exact ⟨k,by omega,w⟩
    · exact ⟨l,by omega,pl,fun i hi h => e ⟨i,hi,h⟩⟩

theorem from_left (f : UnitCurrent E x y φ) (bc : Biconnected b) (large : 2 ≤ s.h)
    (z : V) (hz : z ∈ b.ports) :
    4*(φ z-level s 0)-1 ≤ total b.ports (fun i => up (φ z - φ i)) := by
  let q := fun i => up (φ z - φ i)
  have pos (i : V) : 0 ≤ q i := up_pos _
  have e : level s (s.loc z) = φ z := by unfold level; rw [s.recover z hz]
  have l := s.limit z hz
  obtain ⟨k,hk,u,t⟩ := earliest (fun j => 2*(φ z-level s j)<1) (s.loc z) (by rw [e];grind)
  have c := saturated s q k (by omega) (fun i hi => up_full (by
    have := t i hi
    change 1 ≤ 2*(φ z - level s i)
    grind))
  change _ ≤ total b.ports q
  by_cases last : k = s.loc z
  · have a := two_step s f bc large k (by omega)
    have d : 2*before s k ≤ 1 := by
      by_cases zk : k=0
      · simp [before,zk];grind
      have step := cut_budget s f bc large (k:=k-1) (by omega)
      have v := prev_nonneg s (k-1)
      have w := gap_nonneg s (k-1+1)
      have g : gap s (k-1) = before s k := by unfold gap before;rw [show k-1+1=k by omega]
      grind
    have upper := bounded s q pos k
    rw [last,e] at a
    grind
  · have a := two_step s f bc large (k+1) (by omega)
    have upper := bounded s q pos (k+1+1)
    rw [next s _ (k+1) (by omega),next s _ k (by omega),c] at upper
    have d : 2*(φ z-level s k) ≤ q (s.pt k) := up_low (by exact Rat.le_of_lt u)
    have d' : 2*(φ z-level s (k+1)) ≤ q (s.pt (k+1)) := by
      have le : level s k ≤ level s (k+1) := s.mono _ _ (by omega)
      apply up_low
      change 2*(φ z-level s (k+1)) ≤ 1
      grind
    unfold before at a
    rw [Nat.add_sub_cancel] at a
    grind

#print axioms from_left
end Lollipop.Assembly.Variation
