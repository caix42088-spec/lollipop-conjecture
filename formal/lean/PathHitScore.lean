/-
  Reduction of the actual graph score to a finite sum of explicit times.
  Prefix recurrences and polynomial telescoping for the tail.
-/
import PathHitStep
import Score
namespace Lollipop.Graph.PathHit
open Local
set_option maxHeartbeats 2400000

theorem valid {n p : Nat} {del : Bool} (hd : del = true → 4 ≤ p) :
    Census.Valid (model n p del) (List.finRange n) :=
  ⟨model_sym n p del, model_diag n p del, List.nodup_finRange n,
    List.mem_finRange, model_connected hd⟩

theorem model_time {n p : Nat} {del : Bool}
    (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (g : Census.Valid (model n p del) (List.finRange n)) :
    Census.time g = times n p del := by
  funext i j
  exact Census.exact_time g (.refl _) j _ (step_formula hp hn hd j) i

theorem pairs_map {V W : Type} (xs : List V) (f : V → W) (w : W → W → Rat) :
    pairs w (xs.map f) = pairs (fun i j => w (f i) (f j)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, pairs, pairs, ih]
    simp [total,Function.comp_def]

def score (n p : Nat) (del : Bool) : Rat :=
  pairs (Census.cost (time n p del)) (List.range n)

theorem HT_formula {n p : Nat} {del : Bool}
    (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (g : Census.Valid (model n p del) (List.finRange n)) :
    Census.HT g = score n p del := by
  unfold Census.HT score
  rw [model_time hp hn hd g]
  have vals : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h k
      simp
  rw [← vals, pairs_map]
  rfl

theorem total_snoc {V : Type} (xs : List V) (y : V) (f : V → Rat) :
    total (xs ++ [y]) f = total xs f + f y := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    rw [List.cons_append, cons_total, cons_total, ih]
    grind

theorem pairs_snoc {V : Type} (xs : List V) (y : V) (w : V → V → Rat) :
    pairs w (xs ++ [y]) = pairs w xs + total xs (fun i => w i y) := by
  induction xs with
  | nil => simp [pairs,total] <;> grind
  | cons x xs ih =>
    rw [List.cons_append, pairs, pairs, total_snoc, ih, cons_total]
    grind

theorem total_range (n : Nat) (f : Nat → Rat) :
    total (List.range (n+1)) f = total (List.range n) f + f n := by
  rw [List.range_succ,total_snoc]

theorem pairs_range (n : Nat) (w : Nat → Nat → Rat) :
    pairs w (List.range (n+1)) =
      pairs w (List.range n) + total (List.range n) (fun i => w i n) := by
  rw [List.range_succ,pairs_snoc]

theorem range_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    total (List.range n) f = total (List.range n) g := by
  unfold total
  rw [List.map_congr_left (f := f) (g := g) (l := List.range n)
    (fun i hi => h _ (List.mem_range.mp hi))]

theorem range_const (n : Nat) (c : Rat) :
    total (List.range n) (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih => rw [total_range, ih]; grind

theorem range_first {n : Nat} (hn : 0 < n) (c d : Rat) :
    total (List.range n) (fun i => if i = 0 then c else d) =
    c + ((n : Rat)-1)*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_range]
    by_cases e : n = 0
    · subst n
      simp [total] <;> grind
    · rw [ih (by omega),ite_eq_right e]
      grind

/-- Fixed choice of direction. This is always a lower bound, even
    when reversing a pair would give a higher score. -/
def directed (n p : Nat) (del : Bool) (i j : Nat) : Rat :=
  if j < p then time n p del j i else time n p del i j

def outward (n p : Nat) (del : Bool) : Rat :=
  pairs (directed n p del) (List.range n)

theorem outward_le (n p : Nat) (del : Bool) : outward n p del ≤ score n p del := by
  apply pairs_mono
  intro i j
  unfold directed Census.cost
  rw [Rat.max_def]
  split <;> split <;> grind

def incoming (n p : Nat) (del : Bool) (j : Nat) : Rat :=
  total (List.range j) (fun i => time n p del i j)

theorem chain_target_step (c t x y : Rat) (le : x ≤ y) :
    chainTime c t x (y+1) = chainTime c t x y + (c+2*y+1) := by
  unfold chainTime
  rw [ite_eq_left le,ite_eq_left (show x ≤ y+1 by grind)]
  grind

theorem incoming_step {n p j : Nat} (del : Bool) (hp : 2 ≤ p) (hj : root p ≤ j) :
    incoming n p del (j+1) = incoming n p del j +
      ((j : Rat)+1) * (mass n p del - 2 * ((n : Rat)-j) + 3) := by
  let c := coreMass p del + 2 * height p j + 1
  have step : ∀ i, i ≤ j → time n p del i (j+1) = time n p del i j + c := by
    intro i hi
    unfold time
    rw [height_succ hj,base_chain hj,base_chain (i := j+1) (by omega),
      chain_target_step _ _ _ _ (height_mono hp hi)]
    unfold c
    grind
  have s : total (List.range j) (fun i => time n p del i (j+1)) =
      total (List.range j) (fun i => time n p del i j + c) :=
    range_congr (fun i hi => step i (by omega))
  have cr := congrArg (fun l : Nat => (l : Rat)) (root_next hp)
  have ec : c = mass n p del - 2 * ((n : Rat)-j) + 3 := by
    unfold c mass height tail
    rw [base_chain hj]
    grind
  unfold incoming
  rw [total_range, s, step j (by omega), time_diag, total_add (List.range j)
      (fun i => time n p del i j) (fun _ => c), range_const, ec]
  grind

/-- Six times the part of the directed score charged to bridges.
    The remaining suffix has l bridges. -/
def bridge6 (n m l : Rat) : Rat :=
  m*l*(l+1)*(3*n-2*l-1) -
    ((2*n+1)*l*(l+1)*(2*l+1)-3*l^2*(l+1)^2-3*n*l*(l+1))

theorem bridge_step (n m l : Rat) :
    bridge6 n m l - bridge6 n m (l-1) = 6*l*(n-l)*(m-2*l+1) := by
  unfold bridge6
  grind

theorem suffix {n p : Nat} (del : Bool) (hp : 2 ≤ p) (j d : Nat)
    (hj : root p ≤ j) (e : j + 1 + d = n) :
    6 * outward n p del =
      6 * pairs (directed n p del) (List.range (j+1)) +
      6 * (d : Rat) * incoming n p del j +
      bridge6 n (mass n p del) d := by
  induction d generalizing j with
  | zero =>
    have ne : j+1 = n := by omega
    rw [ne]
    unfold outward bridge6
    grind
  | succ d ih =>
    have h := ih (j+1) (by omega) (by omega)
    rw [pairs_range, incoming_step del hp hj] at h
    have f : (fun i => directed n p del i (j+1)) =
        (fun i => time n p del i (j+1)) := by
      funext i
      unfold directed
      rw [ite_eq_right (show ¬ j+1 < p by unfold root at hj; omega)]
    rw [f] at h
    change 6 * outward n p del =
      6 * (pairs (directed n p del) (List.range (j+1)) + incoming n p del (j+1)) +
      _ + _ at h
    rw [incoming_step del hp hj] at h
    have q := bridge_step (n : Rat) (mass n p del) ((d+1 : Nat) : Rat)
    rw [show ((d+1 : Nat) : Rat)-1 = (d : Rat) by grind] at q
    have ce := congrArg (fun i : Nat => (i : Rat)) e
    have id : ((d+1 : Nat) : Rat) = (n : Rat)-j-1 := by grind
    rw [id] at q ⊢
    clear ih f
    grind

theorem outward_decomposition {n p : Nat} (del : Bool) (hp : 2 ≤ p) (hn : p ≤ n) :
    6 * outward n p del =
      6 * pairs (directed n p del) (List.range p) +
      6 * tail n p * incoming n p del (root p) +
      bridge6 n (mass n p del) (tail n p) := by
  have h := suffix (n := n) del hp (root p) (n-p) (by omega)
    (by rw [root_next hp]; omega)
  have e := congrArg (fun i : Nat => (i : Rat)) (show n-p+p=n by omega)
  have he : ((n-p : Nat) : Rat) = tail n p := by unfold tail; grind
  rw [root_next hp, he] at h
  exact h

#print axioms HT_formula
#print axioms outward_le
#print axioms outward_decomposition
end Lollipop.Graph.PathHit

