import RankSmallCheck
import RankBridge

namespace Lollipop.Rank.SmallOrder
set_option maxHeartbeats 2000000

def Fraction.value (f : Fraction) : Rat :=
  ((f.num:Int) : Rat) / ((f.den:Int) : Rat) / 6

theorem lt_value (a b : Fraction) (ha : 0 < a.den) (hb : 0 < b.den) (h : lt a b = true) :
    a.value < b.value := by
  unfold lt at h
  have t := Int.ofNat_lt.mpr (of_decide_eq_true h)
  rw [Int.natCast_mul, Int.natCast_mul] at t
  exact fraction_lt (Int.ofNat_lt.mpr ha) (Int.ofNat_lt.mpr hb) t

def entry : Entry → Candidate
  | .L p => .L p
  | .D p => .D p

theorem entry_inj {a b : Entry} (h : entry a = entry b) : a = b := by
  cases a <;> cases b <;> simp_all [entry] <;> omega

def admitted (n : Nat) (i : Entry) : Prop :=
  if n < 145 then valid n i = true else Valid n (entry i)

def exactValue (n : Nat) (i : Entry) : Rat :=
  if n < 145 then (val n i).value else value n (entry i)

structure Report (n : Nat) (w s : Entry) (d : Nat) : Prop where
  winner_valid : admitted n w
  runner_valid : admitted n s
  deleted_valid : admitted n (.D d)
  top_gap : exactValue n s < exactValue n w
  others : ∀ i, admitted n i → i ≠ w → i ≠ s → exactValue n i < exactValue n s
  deleted_gap : ∀ p, admitted n (.D p) → p ≠ d →
    exactValue n (.D p) < exactValue n (.D d)

theorem val_den {n : Nat} {i : Entry} (h : valid n i = true) : 0 < (val n i).den := by
  cases i with
  | L p =>
    simp [valid] at h
    change 0 < p
    omega
  | D p =>
    simp [valid] at h
    change 0 < p*(p-2)
    exact Nat.mul_pos (by omega) (by omega)

theorem entry_eq {a b : Entry} (h : (a == b) = true) : a = b := by
  cases a with
  | L x =>
    cases b with
    | L y => exact congrArg Entry.L (eq_of_beq (show (x == y) = true from h))
    | D y => contradiction
  | D x =>
    cases b with
    | L y => contradiction
    | D y => exact congrArg Entry.D (eq_of_beq (show (x == y) = true from h))

theorem report_small {n : Nat} (h : checkN n = true) :
    Report n (win n (K n)) (runner n (K n)) (outside n (K n)) := by
  unfold checkN at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨b,⟨⟨hw,hs⟩,hd⟩⟩,top⟩,others⟩ := h
  have hn : n < 145 := by
    simp at b
    omega
  have t := lt_value _ _ (val_den hs) (val_den hw) top
  constructor
  · simpa [admitted, hn] using hw
  · simpa [admitted, hn] using hs
  · simpa [admitted, hn] using hd
  · simpa [exactValue, hn] using t
  · intro i hi ne₁ ne₂
    simp only [admitted, hn, ite_true] at hi
    simp only [exactValue, hn, ite_true]
    apply lt_value _ _ (val_den hi) (val_den hs)
    cases i with
    | L p =>
      simp [valid] at hi
      have l := List.all_eq_true.mp others p (List.mem_range.mpr (by omega))
      simp [beq_iff_eq] at l
      change lt (Lvalue n p) _ = true
      exact ((l.1.resolve_left (by omega)).resolve_left (fun a => a.elim (fun e => ne₁ (entry_eq e)) (fun e => ne₂ (entry_eq e))))
    | D p =>
      simp [valid] at hi
      have l := List.all_eq_true.mp others p (List.mem_range.mpr (by omega))
      simp [beq_iff_eq] at l
      exact (l.2.resolve_left (by omega)).1.resolve_left (fun e => ne₂ (entry_eq e))
  · intro p hi ne
    simp only [admitted, hn, ite_true] at hi
    simp only [exactValue, hn, ite_true]
    apply lt_value _ _ (val_den hi) (val_den hd)
    simp [valid] at hi
    have l := List.all_eq_true.mp others p (List.mem_range.mpr (by omega))
    simp [beq_iff_eq] at l
    exact (l.2.resolve_left (by omega)).2.resolve_left ne


theorem K_pivot (n : Nat) : (K n : Int) = pivot n := by
  have eq : 21*(n:Int)^2 = ((21*n*n:Nat):Int) := by
    simp only [Int.natCast_mul]
    grind
  unfold K pivot root21
  rw [eq, Int.toNat_natCast, Int.natCast_ediv, Int.natCast_add]
  rfl

theorem R_r {n k : Nat} (h : 0 ≤ r n k) : (R n k : Int) = r n k := by
  have e : r n k = ((n*n+n*k:Nat):Int)-((5*k*k:Nat):Int) := by
    unfold r
    simp only [Int.natCast_mul, Int.natCast_add]
    grind
  unfold R
  rw [Int.natCast_sub (by omega), ← e]

theorem report_large {n : Nat} (hn : 145 ≤ n) :
    Report n (win n (K n)) (runner n (K n)) (outside n (K n)) := by
  let k := K n
  have hp : (k:Int) = pivot n := K_pivot n
  obtain ⟨a, _, b, _⟩ := pivot_bounds (n:=(n:Int)) (by omega)
  rw [← hp] at a b
  have er := R_r b
  have h₁ : (R n k < 3*k-3) = (r n k < 3*(k:Int)-3) := propext (by omega)
  have h₂ : (R n k < 6*k) = (r n k < 6*(k:Int)) := propext (by omega)
  have h₃ : (R n k ≤ 10*k-n-2) = (r n k ≤ 10*(k:Int)-n-2) := propext (by omega)
  have ew : entry (win n k) = first n k := by
    unfold win first
    by_cases hh : 3*k-3 ≤ R n k
    · rw [ite_eq_left hh, ite_eq_left (by omega : 3*(k:Int)-3 ≤ r n k)]
      simp only [entry, Int.natCast_add, Int.natCast_one]
    · rw [ite_eq_right hh, ite_eq_right (by omega : ¬3*(k:Int)-3 ≤ r n k)]
      rfl
  have es : entry (runner n k) = second n k := by
    unfold runner second
    rw [ite_eq_right (by omega : n ≠ 6), ite_eq_right (by omega : n ≠ 7)]
    simp only [h₁, h₂, h₃, apply_ite entry]
    simp only [entry, Int.natCast_add, Int.natCast_one]
    rfl
  have ed : (outside n k:Int) = bestD n k := by
    unfold outside bestD
    split <;> split <;> omega
  have rnk := ranking_pivot n hn
  rw [← hp, ← ew, ← es, ← ed] at rnk
  have nf : ¬ n < 145 := by omega
  constructor
  · simpa [admitted, nf] using rnk.winner_valid
  · simpa [admitted, nf] using rnk.runner_valid
  · simpa [admitted, nf, entry, Valid] using rnk.deleted_valid
  · simpa [exactValue, nf] using rnk.top_gap.lt
  · intro i hi ne₁ ne₂
    simp only [admitted, ite_eq_right nf] at hi
    simp only [exactValue, ite_eq_right nf]
    exact (rnk.others (entry i) hi (fun e => ne₁ (entry_inj e)) (fun e => ne₂ (entry_inj e))).lt
  · intro p hi ne
    simp only [admitted, ite_eq_right nf, entry, Valid] at hi
    simp only [exactValue, ite_eq_right nf, entry]
    change p ≠ outside n k at ne
    exact (rnk.deleted_gap p hi (fun e => ne (Int.ofNat_inj.mp e))).lt

theorem all_orders (n : Nat) (hn : 6 ≤ n) :
    Report n (win n (K n)) (runner n (K n)) (outside n (K n)) := by
  by_cases h : n ≤ 144
  · exact report_small (all_checked hn h)
  · exact report_large (by omega)

#print axioms all_orders
end Lollipop.Rank.SmallOrder
