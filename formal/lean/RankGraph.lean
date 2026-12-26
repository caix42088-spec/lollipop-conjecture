import PathHitDirection
import RankUnified

/-! Exact positive-part corrections, computed from the actual hitting times. -/
namespace Lollipop.Graph.PathHit.Correction
open Local Rank.SmallOrder
set_option maxHeartbeats 1800000

variable {n p i j : Nat} {del : Bool}

theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a-b:Nat):Rat) = (a:Rat)-(b:Rat) := by
  have e := congrArg (fun x : Nat => (x:Rat)) (Nat.sub_add_cancel h)
  grind

def den (p : Nat) (del : Bool) := if del then p*(p-2) else p

def edgeCount (n p : Nat) (del : Bool) :=
  if del then c2 p+(n-p)-1 else c2 p+(n-p)

def zeroGap (n p : Nat) (del : Bool) :=
  if del then 4*p*(n-p) else 4*(n-p)

def gain (n p : Nat) (del : Bool) :=
  if del then 4*(n-p)*(p-2)+2*(n-p) else 4*(n-p)

def loss (p : Nat) (del : Bool) := if del then (p+3)*(p-2) else 0

def extra (n p : Nat) (del : Bool) (i j : Nat) : Rat :=
  6*scale p del*(Census.cost (time n p del) i j - directed n p del i j)

def increment (n p : Nat) (del : Bool) (j : Nat) :=
  let m := edgeCount n p del
  let d := den p del
  let t := n-p
  d*tail6 t m j +
    6*(zeroGap n p del+4*d*j*t-2*d*j*(m+j)) +
    6*(p-2)*(gain n p del+4*d*j*t-(loss p del+2*d*j*(m+j)))

theorem den_scale (hp : 2 ≤ p) : (den p del : Rat) = scale p del := by
  unfold den scale factor
  cases del <;> simp only [Bool.false_eq_true,↓reduceIte,Rat.natCast_mul,cast_sub hp] <;> grind

theorem count_mass (hp : 2 ≤ p) (hn : p ≤ n) :
    2*(edgeCount n p del:Rat) = coreMass p del + 2*tail n p := by
  have e := congrArg (fun x : Nat => (x:Rat)) (twice_c2 p)
  simp only [Rat.natCast_mul,cast_sub (by omega : 1 ≤ p)] at e
  have hc : 1 ≤ c2 p := by
    have f := twice_c2 p
    have h := Nat.mul_le_mul hp (by omega : 1 ≤ p-1)
    omega
  unfold edgeCount coreMass defect tail
  cases del <;> simp only [Bool.false_eq_true,↓reduceIte,
    cast_sub (by omega : 1 ≤ c2 p+(n-p)), Rat.natCast_add, cast_sub hn] <;> grind

private theorem pospart {a b s : Rat} {x y : Nat} (h : 0 < s)
    (e : s*(b-a) = (x:Rat)-(y:Rat)) :
    6*s*(max a b-a) = 6*((x-y:Nat):Rat) := by
  rw [Rat.max_def]
  split
  next l =>
    have z := Rat.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ b-a by grind)
    have g : y ≤ x := Rat.natCast_le_natCast.mp (by grind)
    rw [cast_sub g]
    grind
  next l =>
    have z := Rat.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ a-b by grind)
    have g : x ≤ y := Rat.natCast_le_natCast.mp (by grind)
    rw [Nat.sub_eq_zero_of_le g]
    grind

theorem root_gap (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hi : i < root p) :
    scale p del*(time n p del (root p) i-time n p del i (root p)) =
      if i=0 then (zeroGap n p del:Rat)
      else (gain n p del:Rat)-(loss p del:Rat) := by
  obtain ⟨a,b⟩ := root_roles (n:=n) hp hd hi
  rw [show scale p del*(time n p del (root p) i-time n p del i (root p)) =
      scaled n p del (root p) i - scaled n p del i (root p) by unfold scaled; grind, a,b]
  unfold RZ ZR RU UR UU mass coreMass factor defect tail gain loss zeroGap
  cases del <;> simp only [Bool.false_eq_true,↓reduceIte,
    Rat.natCast_add,Rat.natCast_mul,cast_sub hp,cast_sub hn] <;> split <;> grind

theorem root_extra (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hi : i < root p) :
    extra n p del i (root p) = if i=0 then 0 else 6*((loss p del-gain n p del:Nat):Rat) := by
  have h := root_gap hp hn hd hi
  unfold extra Census.cost directed
  rw [ite_eq_left (root_lt hp), show max (time n p del i (root p)) (time n p del (root p) i)
    = max (time n p del (root p) i) (time n p del i (root p)) by
    rw [Rat.max_def,Rat.max_def]; split <;> split <;> grind]
  by_cases z : i=0
  · rw [ite_eq_left z] at h ⊢
    have a := pospart (x:=0) (y:=zeroGap n p del) (a:=time n p del (root p) i)
      (b:=time n p del i (root p)) (scale_pos hp hd) (by grind)
    simpa using a
  rw [ite_eq_right z] at h ⊢
  exact pospart (scale_pos hp hd) (by grind)

theorem below_extra (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hij : i < j) (hj : j < root p) : extra n p del i j = 0 := by
  obtain ⟨a,b⟩ := below_roles (n:=n) hp hd hij hj
  have r : scaled n p del i j ≤ scaled n p del j i := by
    rw [a,b]
    split
    · have h := le_cast hn
      have q := le_cast hp
      have pos := Rat.mul_nonneg (show 0 ≤ (p:Rat) by grind) (show 0 ≤ (p:Rat)-1 by grind)
      unfold UZ ZU UU tail mass coreMass factor defect
      cases del
      · simp <;> grind
      · have v := le_cast (hd rfl)
        simp only [↓reduceIte,tail]
        grind
    · grind
  have g : time n p del i j ≤ time n p del j i := by
    unfold scaled at r
    exact Rat.le_of_mul_le_mul_left r (scale_pos hp hd)
  unfold extra Census.cost directed
  rw [ite_eq_left (show j < p by unfold root at hj; omega), Rat.max_def, ite_eq_left g]
  grind

theorem core_extra (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p) :
    pairs (extra n p del) (List.range p) =
      ((6*(p-2)*(loss p del-gain n p del):Nat):Rat) := by
  have h (j : Nat) (hj : j ≤ root p) : pairs (extra n p del) (List.range j) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pairs_range, ih (by omega),
        range_congr (g:=fun _ => 0) (fun _ hi => below_extra hp hn hd hi (by omega)), total_zero]
      grind
  have e : pairs (extra n p del) (List.range (root p+1)) =
      ((6*(p-2)*(loss p del-gain n p del):Nat):Rat) := by
    rw [pairs_range,h _ (by omega),
      range_congr (g:=fun i => if i=0 then 0 else 6*((loss p del-gain n p del:Nat):Rat))
        (fun _ hi => root_extra hp hn hd hi),
      range_first (root_pos hp)]
    have cr := congrArg (fun i : Nat => (i:Rat)) (root_next hp)
    simp only [Rat.natCast_mul, cast_sub hp]
    grind
  rwa [root_next hp] at e


theorem height_add (p k : Nat) : height p (root p+k) = (k:Rat) := by
  unfold height
  rw [base_chain (by omega)]
  grind

theorem core_to_chain (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hi : i < root p) (hj : 1 ≤ j) :
    let m := edgeCount n p del
    let d := den p del
    let t := n-p
    extra n p del i (root p+j) =
    if i=0 then 6*((zeroGap n p del+4*d*j*t-2*d*j*(m+j):Nat):Rat)
    else 6*((gain n p del+4*d*j*t-(loss p del+2*d*j*(m+j)):Nat):Rat) := by
  dsimp only
  have h := root_next hp
  have hjp : p ≤ root p+j := by omega
  have a := tail_advantage (n:=n) del hp (by omega : i < root p+j) hjp
  have hip : i < p := by omega
  rw [base_core hip, height_core hip, height_add] at a
  have b := root_gap hp hn hd hi
  have m := count_mass (del:=del) hp hn
  have c : scale p del*(time n p del (root p+j) i-time n p del i (root p+j)) =
      scale p del*(time n p del (root p) i-time n p del i (root p)) +
      4*scale p del*(j:Rat)*tail n p - 2*scale p del*(j:Rat)*((edgeCount n p del:Rat)+j) := by
    rw [show time n p del (root p+j) i - time n p del i (root p+j) =
      -(time n p del i (root p+j) - time n p del (root p+j) i) by grind, a]
    rw [show coreMass p del = 2*(edgeCount n p del:Rat)-2*tail n p by grind]
    grind
  rw [b] at c
  unfold extra Census.cost directed
  rw [ite_eq_right (show ¬ root p+j < p by omega)]
  by_cases z : i=0
  · rw [ite_eq_left z] at c ⊢
    apply pospart (scale_pos hp hd)
    simp only [Rat.natCast_add,Rat.natCast_mul,cast_sub hn,den_scale hp]
    unfold tail at c
    grind
  · rw [ite_eq_right z] at c ⊢
    apply pospart (scale_pos hp hd)
    simp only [Rat.natCast_add,Rat.natCast_mul,cast_sub hn,den_scale hp]
    unfold tail at c
    grind

theorem chain_to_chain (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p)
    (hij : i < j) :
    let m := edgeCount n p del
    let d := den p del
    let t := n-p
    extra n p del (root p+i) (root p+j) =
      ((d*(12*(j-i)*(2*t-(m+j+i))):Nat):Rat) := by
  dsimp only
  have h := root_next hp
  have hjp : p ≤ root p+j := by omega
  have a := tail_advantage (n:=n) del hp (by omega : root p+i < root p+j) hjp
  rw [base_chain (by omega), height_add, height_add] at a
  have m := count_mass (del:=del) hp hn
  let f := den p del * 2 * (j-i)
  have c : scale p del*(time n p del (root p+j) (root p+i)-time n p del (root p+i) (root p+j)) =
      ((f*(2*(n-p)):Nat):Rat) - ((f*(edgeCount n p del+j+i):Nat):Rat) := by
    rw [show time n p del (root p+j) (root p+i) - time n p del (root p+i) (root p+j) =
      -(time n p del (root p+i) (root p+j) - time n p del (root p+j) (root p+i)) by grind, a]
    rw [show coreMass p del = 2*(edgeCount n p del:Rat)-2*tail n p by grind]
    unfold f tail
    simp only [Rat.natCast_add,Rat.natCast_mul,cast_sub hn,cast_sub (by omega : i ≤ j),den_scale hp]
    grind
  unfold extra Census.cost directed
  rw [ite_eq_right (show ¬ root p+j < p by omega),pospart (scale_pos hp hd) c,
    ← Nat.mul_sub]
  unfold f
  simp only [Rat.natCast_mul]
  grind


theorem split_range (a b : Nat) (f : Nat → Rat) :
    total (List.range (a+b)) f = total (List.range a) f +
      total (List.range b) (fun i => f (a+i)) := by
  induction b with
  | zero => simp [total] <;> grind
  | succ b ih =>
    rw [show a+b.succ=a+b+1 by omega, total_range, ih, total_range b]
    grind

theorem cast_sumBefore (j : Nat) (f : Nat → Nat) :
    (sumBefore f j : Rat) = total (List.range j) (fun i => (f i : Rat)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [sumBefore, Rat.natCast_add, ih, total_range]

theorem extra_column (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p) (hj : 1 ≤ j) :
    total (List.range (root p+j)) (fun i => extra n p del i (root p+j)) =
      (increment n p del j : Rat) := by
  rw [split_range]
  let m := edgeCount n p del
  let d := den p del
  let t := n-p
  let z := zeroGap n p del+4*d*j*t-2*d*j*(m+j)
  let g := gain n p del+4*d*j*t-(loss p del+2*d*j*(m+j))
  let f := fun i => 12*(j-i)*(2*t-(m+j+i))
  rw [range_congr (g:=fun i => if i=0 then 6*(z:Rat) else 6*(g:Rat))
      (fun _ hi => core_to_chain hp hn hd hi hj),range_first (root_pos hp)]
  have e : total (List.range j) (fun i => extra n p del (root p+i) (root p+j)) =
      (d:Rat)*(tail6 t m j:Rat) := by
    rw [tail_sum,cast_sumBefore,← total_scalar]
    apply range_congr
    intro i hi
    rw [chain_to_chain hp hn hd hi,Rat.natCast_mul]
  rw [e]
  change _ = ((d*tail6 t m j + 6*z + 6*(p-2)*g:Nat):Rat)
  have cr := congrArg (fun i : Nat => (i:Rat)) (root_next hp)
  simp only [Rat.natCast_add, Rat.natCast_mul, cast_sub hp]
  grind

theorem sum_extra (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p) (t : Nat) :
    pairs (extra n p del) (List.range (p+t)) =
    ((6*(p-2)*(loss p del-gain n p del)+sumTo (increment n p del) t:Nat):Rat) := by
  induction t with
  | zero => simpa [sumTo] using core_extra hp hn hd
  | succ t ih =>
    have e := extra_column hp hn hd (by omega : 1 ≤ t+1)
    rw [show root p+(t+1)=p+t by unfold root; omega] at e
    rw [show p+t.succ=p+t+1 by omega, pairs_range, ih, e, sumTo]
    simp only [Rat.natCast_add]
    grind

theorem scaled_correction (hp : 2 ≤ p) (hn : p ≤ n) (hd : del = true → 4 ≤ p) :
    6*scale p del*score n p del =
      6*scale p del*outward n p del +
      ((6*(p-2)*(loss p del-gain n p del)+sumTo (increment n p del) (n-p):Nat):Rat) := by
  have e := sum_extra hp hn hd (n-p)
  rw [show p+(n-p)=n by omega] at e
  have f : (fun i j => 6*scale p del*Census.cost (time n p del) i j) =
      (fun i j => 6*scale p del*directed n p del i j + extra n p del i j) := by
    funext i j
    unfold extra
    grind
  unfold score outward
  rw [← pairs_scalar, f, pairs_add (List.range n)
    (fun i j => 6*scale p del*directed n p del i j) (extra n p del), pairs_scalar, e]

#print axioms scaled_correction
end Lollipop.Graph.PathHit.Correction
