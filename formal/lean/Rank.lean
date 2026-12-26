import RankSigns

/-!
Two strict places over the union of both candidate families, and the
strict maximizer within the deleted-edge family. The domain is the closed
band selected by the structural part of the second manuscript.
-/
namespace Lollipop.Rank
set_option maxHeartbeats 1600000

inductive Candidate where
  | L (p : Int)
  | D (p : Int)
  deriving DecidableEq, Repr

open Candidate

def Valid (n : Int) : Candidate → Prop
  | L p | D p => Band n p

def score (n : Int) : Candidate → Score
  | L p => Z n p
  | D p => W n p

def Loses (n : Int) (x y : Candidate) : Prop :=
  0 < (score n x).den ∧ 0 < (score n y).den ∧ Below (score n x) (score n y)

variable {n k p q : Int} {x y z : Candidate}

theorem Loses.trans (a : Loses n x y) (b : Loses n y z) : Loses n x z :=
  ⟨a.1, b.2.1, a.2.2.trans b.2.2 a.1 b.1 b.2.1⟩

theorem Loses.ne (a : Loses n x y) : x ≠ y := by
  rintro rfl
  exact Int.lt_irrefl _ a.2.2

private theorem valid_den (hn : 145 ≤ n) (h : Valid n x) : 0 < (score n x).den := by
  cases x with
  | L p => exact (Z_small hn h).1
  | D p => exact (W_small hn h).1

private theorem lose (hn : 145 ≤ n) (a : Valid n x) (b : Valid n y)
    (c : Below (score n x) (score n y)) : Loses n x y :=
  ⟨valid_den hn a, valid_den hn b, c⟩

private theorem chain (R : Candidate → Candidate → Prop)
    (tr : ∀ {x y z}, R x y → R y z → R x z)
    (f : Int → Candidate) (a : Int) (d : Nat) (hd : 0 < d)
    (step : ∀ i : Int, a ≤ i → i < a+d → R (f i) (f (i+1))) :
    R (f a) (f (a+d)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    have e := step (a+d) (by omega) (by omega)
    rw [show a+↑(d+1) = a+(d:Int)+1 by omega]
    by_cases hz : d=0
    · subst d
      simpa using e
    · exact tr (ih (by omega) (fun i l u => step i l (by omega))) e

private theorem climb (f : Int → Candidate) (h : p < q)
    (step : ∀ i : Int, p ≤ i → i < q → Loses n (f i) (f (i+1))) :
    Loses n (f p) (f q) := by
  have e : p+↑(q-p).toNat = q := by omega
  have a := chain (Loses n) Loses.trans f p (q-p).toNat (by omega)
    (fun i l u => step i l (by omega))
  rwa [e] at a

private theorem fall (f : Int → Candidate) (h : p < q)
    (step : ∀ i : Int, p ≤ i → i < q → Loses n (f (i+1)) (f i)) :
    Loses n (f q) (f p) := by
  have e : p+↑(q-p).toNat = q := by omega
  have a := chain (fun x y => Loses n y x) (fun a b => b.trans a) f p (q-p).toNat
    (by omega) (fun i l u => step i l (by omega))
  rwa [e] at a

private theorem left_steps (hn : 145 ≤ n) (h₀ : 0 ≤ r n k)
    (hp : Band n p) (hq : Band n q) (h : p < q) (u : q ≤ k) :
    Loses n (L p) (L q) ∧ Loses n (D p) (D q) := by
  unfold Band at hp hq
  have both (i : Int) (l : p ≤ i) (v : i < q) :
      Loses n (L i) (L (i+1)) ∧ Loses n (D i) (D (i+1)) := by
    have a : Band n i := by unfold Band; omega
    have b : Band n (i+1) := by unfold Band; omega
    have mono := root_mono (n:=n) (p:=i+1) (q:=k) (by omega) (by omega) (by omega)
    have e := shift_r n i
    exact ⟨lose hn a b (Z_up hn a b (by omega)), lose hn a b (W_up hn a b (by omega))⟩
  exact ⟨climb L h (fun i l v => (both i l v).1), climb D h (fun i l v => (both i l v).2)⟩

private theorem right_steps (hn : 145 ≤ n) (h₁ : r n (k+1) < 0)
    (hk : Band n (k+1)) (hp : Band n p) (hq : Band n q) (h : p < q) (u : k+1 ≤ p) :
    Loses n (L q) (L p) ∧ Loses n (D q) (D p) := by
  unfold Band at hp hq hk
  have both (i : Int) (l : p ≤ i) (v : i < q) :
      Loses n (L (i+1)) (L i) ∧ Loses n (D (i+1)) (D i) := by
    have a : Band n i := by unfold Band; omega
    have b : Band n (i+1) := by unfold Band; omega
    have mono := root_mono (n:=n) (p:=k+1) (q:=i) (by omega) (by omega) (by omega)
    exact ⟨lose hn b a (Z_down hn a b (by omega)), lose hn b a (W_down hn a b (by omega))⟩
  exact ⟨fall L h (fun i l v => (both i l v).1), fall D h (fun i l v => (both i l v).2)⟩

def first (n k : Int) : Candidate :=
  if 3*k-3 ≤ r n k then L (k+1) else L k

def bestD (n k : Int) : Int :=
  if 3*k-9 ≤ r n k then k+1 else k

def second (n k : Int) : Candidate :=
  if r n k < 3*k-3 then L (k+1)
  else if r n k < 6*k then L k
  else if r n k ≤ 10*k-n-2 then D (k+1)
  else L (k+2)

/-- Strict inequalities imply uniqueness of both places and of the D maximum. -/
structure Ranking (n : Int) (winner runner : Candidate) (d : Int) : Prop where
  winner_valid : Valid n winner
  runner_valid : Valid n runner
  deleted_valid : Band n d
  top_gap : Loses n runner winner
  others : ∀ c, Valid n c → c ≠ winner → c ≠ runner → Loses n c runner
  deleted_gap : ∀ p, Band n p → p ≠ d → Loses n (D p) (D d)

theorem deleted_winner (hn : 145 ≤ n) (hk : 0 ≤ k)
    (h₀ : 0 ≤ r n k) (h₁ : r n (k+1) < 0) :
    Band n (bestD n k) ∧ ∀ p, Band n p → p ≠ bestD n k →
    Loses n (D p) (D (bestD n k)) := by
  obtain ⟨_, a, b, _, _⟩ := window hn hk h₀ h₁
  unfold bestD
  split
  · rename_i h
    have e : Loses n (D k) (D (k+1)) := lose hn a b (W_up hn a b h)
    refine ⟨b, ?_⟩
    intro p hp ne
    by_cases l : p < k
    · exact (left_steps hn h₀ hp a l (by omega)).2.trans e
    by_cases eq : p = k
    · subst p; exact e
    exact (right_steps hn h₁ b b hp (by omega) (by omega)).2
  · rename_i h
    have e : Loses n (D (k+1)) (D k) := lose hn b a (W_down hn a b (by omega))
    refine ⟨a, ?_⟩
    intro p hp ne
    by_cases l : p < k
    · exact (left_steps hn h₀ hp a l (by omega)).2
    by_cases eq : p = k+1
    · subst p; exact e
    exact (right_steps hn h₁ b b hp (by omega) (by omega)).2.trans e

private def AtMost (n : Int) (c s : Candidate) : Prop := c = s ∨ Loses n c s

private theorem AtMost.strict (a : AtMost n y z) (b : Loses n x y) : Loses n x z := by
  rcases a with rfl | e
  · exact b
  · exact b.trans e

private theorem AtMost.except (a : AtMost n x y) (h : x ≠ y) : Loses n x y :=
  a.resolve_left h

/-- All entries except L_k,L_{k+1} are covered by three upper bounds.
    On the far left, use (IV) at k to put L_{k−1} below D_k. -/
private theorem finish (hn : 145 ≤ n) (hk : 0 ≤ k)
    (h₀ : 0 ≤ r n k) (h₁ : r n (k+1) < 0)
    (a : Valid n x) (b : Valid n y) (gap : Loses n y x)
    (l₀ : L k = x ∨ AtMost n (L k) y)
    (l₁ : L (k+1) = x ∨ AtMost n (L (k+1)) y)
    (l₂ : AtMost n (L (k+2)) y)
    (d₀ : AtMost n (D k) y)
    (d₁ : AtMost n (D (k+1)) y) :
    Ranking n x y (bestD n k) := by
  obtain ⟨m, c, d, e, _⟩ := window hn hk h₀ h₁
  obtain ⟨v, w⟩ := deleted_winner hn hk h₀ h₁
  refine ⟨a,b,v,gap,?_,w⟩
  intro i hi hne hne'
  cases i with
  | D p =>
    have h : AtMost n (D (bestD n k)) y := by
      unfold bestD; split
      · exact d₁
      · exact d₀
    by_cases eq : p = bestD n k
    · subst p; exact h.except hne'
    exact h.strict (w p hi eq)
  | L p =>
    by_cases eq : p = k
    · subst p; exact (l₀.resolve_left hne).except hne'
    by_cases eq' : p = k+1
    · subst p; exact (l₁.resolve_left hne).except hne'
    by_cases eq'' : p = k+2
    · subst p; exact l₂.except hne'
    by_cases u : p < k
    · have j : -1 ≤ V n k := by unfold V; unfold Band at c; omega
      have g : Loses n (L (k-1)) (D k) := lose hn m c (left_W hn c m j)
      by_cases h : p = k-1
      · subst p; exact d₀.strict g
      exact d₀.strict ((left_steps hn h₀ hi m (by omega) (by omega)).1.trans g)
    exact l₂.strict (right_steps hn h₁ d e hi (by omega) (by omega)).1

theorem ranking_int (hn : 145 ≤ n) (hk : 0 ≤ k)
    (h₀ : 0 ≤ r n k) (h₁ : r n (k+1) < 0) :
    Ranking n (first n k) (second n k) (bestD n k) := by
  obtain ⟨_, a, b, c, ht⟩ := window hn hk h₀ h₁
  have z : Loses n (L (k+2)) (L (k+1)) :=
    (right_steps hn h₁ b b c (by omega) (by omega)).1
  have d : Loses n (D (k+1)) (L (k+1)) := lose hn b b (deletion_loss hn b)
  unfold first second
  by_cases row1 : r n k < 3*k-3
  · rw [ite_eq_right (by omega : ¬3*k-3 ≤ r n k), ite_eq_left row1]
    have top : Loses n (L (k+1)) (L k) := lose hn b a (Z_down hn a b row1)
    have w : Loses n (D k) (L (k+1)) := lose hn a b (right_Z hn a b (by omega))
    exact finish hn hk h₀ h₁ a b top (.inl rfl) (.inr (.inl rfl))
      (.inr z) (.inr w) (.inr d)
  rw [ite_eq_left (by omega : 3*k-3 ≤ r n k), ite_eq_right row1]
  have top : Loses n (L k) (L (k+1)) := lose hn a b (Z_up hn a b (by omega))
  have dk : Loses n (D k) (L k) := lose hn a a (deletion_loss hn a)
  have vb := shift_V n k
  have rb := shift_r n k
  have ex := exclude_six n (k+1)
  have low : 6*k ≤ 10*k-n-2 := by unfold Band at a; omega
  have a' : Band n (k+1-1) := by rwa [show k+1-1=k by omega]
  have c' : Band n (k+1+1) := by rwa [show k+1+1=k+2 by omega]
  by_cases row2 : r n k < 6*k
  · rw [ite_eq_left row2]
    have wz : Loses n (D (k+1)) (L k) := by
      have e := left_Z hn b a' ht (by omega)
      rw [show k+1-1=k by omega] at e
      exact lose hn b a e
    have zw : Loses n (L (k+2)) (D (k+1)) := by
      have e := right_W hn b c' ht (by omega)
      rw [show k+1+1=k+2 by omega] at e
      exact lose hn c b e
    exact finish hn hk h₀ h₁ b a top (.inr (.inl rfl)) (.inl rfl)
      (.inr (zw.trans wz)) (.inr dk) (.inr wz)
  rw [ite_eq_right row2]
  have lw : Loses n (L k) (D (k+1)) := by
    have e := left_W hn b a' (by omega)
    rw [show k+1-1=k by omega] at e
    exact lose hn a b e
  by_cases row3 : r n k ≤ 10*k-n-2
  · rw [ite_eq_left row3]
    have zw : Loses n (L (k+2)) (D (k+1)) := by
      have e := right_W hn b c' ht (by omega)
      rw [show k+1+1=k+2 by omega] at e
      exact lose hn c b e
    exact finish hn hk h₀ h₁ b b d (.inr (.inr lw)) (.inl rfl)
      (.inr zw) (.inr (dk.trans lw)) (.inl rfl)
  rw [ite_eq_right row3]
  have wz : Loses n (D (k+1)) (L (k+2)) := by
    have e := right_Z hn b c' (by omega)
    rw [show k+1+1=k+2 by omega] at e
    exact lose hn b c e
  exact finish hn hk h₀ h₁ b c z (.inr (.inr (lw.trans wz))) (.inl rfl)
    (.inl rfl) (.inr (dk.trans (lw.trans wz))) (.inr wz)

/-- Direct natural-number version for an externally chosen root bracket. -/
theorem ranking (n k : Nat) (hn : 145 ≤ n)
    (h₀ : 0 ≤ r n k) (h₁ : r n (k+1) < 0) :
    Ranking n (first n k) (second n k) (bestD n k) :=
  ranking_int (by omega) (by omega) h₀ h₁

/-- The executable root rule supplies both hypotheses, for every n ≥ 145. -/
theorem ranking_pivot (n : Nat) (hn : 145 ≤ n) :
    Ranking n (first n (pivot n)) (second n (pivot n)) (bestD n (pivot n)) := by
  obtain ⟨a, _, b, c⟩ := pivot_bounds (n:=(n:Int)) (by omega)
  exact ranking_int (by omega) (by omega) b c

theorem fourth_row (h₁ : r n (k+1) < 0) :
    10*k-n-2 < r n k ↔ r n (k+1) = -5 ∨ r n (k+1) = -3 := by
  have h := shift_r n k
  have ex := exclude_six n (k+1)
  constructor
  · intro u
    exact rare_values (n:=n) (p:=k+1) (by omega) h₁
  · intro u; omega

#print axioms ranking_pivot
#print axioms fourth_row
end Lollipop.Rank
