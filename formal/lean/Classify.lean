import HitCert
import Models
namespace Lollipop.Census
open Graph
set_option maxHeartbeats 1800000
variable {V : Type} {A : V → V → Bool} {xs ys : List V}
abbrev Label := Nat × Bool × Nat

def form (n p : Nat) (b : Bool) := tab (model n p b) (List.finRange n)
def IsModel (A : V → V → Bool) (xs : List V) (n p : Nat) (b : Bool) : Prop :=
  ∃ ys, ys.Perm xs ∧ tab A ys = form n p b

def IsL (A : V → V → Bool) (xs : List V) (n : Nat) : Prop :=
  ∃ p, 2 ≤ p ∧ p ≤ n ∧ IsModel A xs n p false

theorem modelGraph (n p : Nat) (b : Bool) (ok : b = true → 4 ≤ p) :
    Valid (model n p b) (List.finRange n) :=
  ⟨model_sym n p b,model_diag n p b,List.nodup_finRange n,List.mem_finRange,model_connected ok⟩

def Ranked (n bound : Nat) (targets : List Label) (g : Valid A xs) : Prop :=
  2 * HT g < (bound:Rat) ∨
    ∃ q ∈ targets, IsModel A xs n q.1 q.2.1 ∧ 2 * HT g = q.2.2

def Certified (n bound : Nat) (targets : List Label) (m : Adj) : Prop :=
  ∀ {V : Type} {A : V → V → Bool} {xs ys : List V},
    Valid A xs → ys.Perm xs → tab A ys = m →
      ∀ g : Valid A xs, Ranked n bound targets g

variable {n bound : Nat} {targets : List Label} {m : Adj}

theorem discard (s : List Bool) (ok : cutCheck m s = true) : Certified n bound targets m := by
  intro V A xs ys g e eq
  rw [← eq] at ok
  exact False.elim (cut_impossible g e ok)

theorem below (d : Nat) (h : Mat Nat)
    (ok : (agrees d m h && 2 * points m.length h < bound * d) = true) :
    Certified n bound targets m := by
  intro V A xs ys _ e eq g
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
  have hd : 0 < (d:Rat) :=
    Rat.natCast_pos.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1)
  have he : ((2 * points m.length h : Nat):Rat) < ((bound * d : Nat):Rat) :=
    Rat.natCast_lt_natCast.mpr (of_decide_eq_true hb)
  have hm : m.length = ys.length := by rw [← eq];simp [tab]
  rw [Rat.natCast_mul,Rat.natCast_mul,hm,← certify g e (eq.symm ▸ ha)] at he
  left
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  grind

theorem tagged (d : Nat) (h : Mat Nat) (p : List Nat) (q : Label)
    (ok : (agrees d m h && 2 * points m.length h == q.2.2 * d &&
      p.isPerm (List.range m.length) && reorder m p == form n q.1 q.2.1 &&
      targets.contains q) = true) : Certified n bound targets m := by
  intro V A xs ys _ e eq g
  simp only [Bool.and_eq_true,List.isPerm_iff,List.contains_iff_mem,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hq⟩,mem⟩ := ok
  have hd : 0 < (d:Rat) :=
    Rat.natCast_pos.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1)
  have he : ((2 * points m.length h : Nat):Rat) = ((q.2.2 * d : Nat):Rat) := congrArg Nat.cast hb
  have hm : m.length = ys.length := by rw [← eq];simp [tab]
  rw [Rat.natCast_mul,Rat.natCast_mul,hm,← certify g e (eq.symm ▸ ha)] at he
  refine Or.inr ⟨q,mem,?_,?_⟩
  · rw [hm] at hp
    cases ys with
    | nil =>
      have hn := hp.eq_nil
      subst p
      rw [← eq] at hq
      exact ⟨_,e,hq⟩
    | cons x tail =>
      rw [← eq,reorder_tab A _ x hp] at hq
      exact ⟨_,(pick_perm _ x hp).trans e,hq⟩
  · apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hd <;> grind

theorem lifted {pool : List Adj} (c : Covers n pool) (w : ∀ m ∈ pool, Certified n bound targets m)
    (g : Valid A xs) (h : xs.length = n) : Ranked n bound targets g := by
  obtain ⟨ys,e,t⟩ := c A g.sym g.diag xs h
  exact w _ t g e rfl g

/-- Explicit value for an actual graph from a solution on its vertex list. -/
theorem achieves (g : Valid A xs) (d v : Nat) (h : Mat Nat)
    (ok : (agrees d (tab A xs) h && 2*points xs.length h == v*d) = true) :
    2*HT g = (v:Rat) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
  have hd : 0 < (d:Rat) :=
    Rat.natCast_pos.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1)
  have he : ((2*points xs.length h:Nat):Rat) = ((v*d:Nat):Rat) := congrArg Nat.cast (eq_of_beq hb)
  rw [Rat.natCast_mul,Rat.natCast_mul,← certify g (.refl _) ha] at he
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hd <;> grind

#print axioms below
#print axioms tagged
#print axioms lifted
end Lollipop.Census
