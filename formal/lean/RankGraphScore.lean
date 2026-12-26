import RankGraph
namespace Lollipop.Graph.PathHit.Correction
open Local Rank.SmallOrder
set_option maxHeartbeats 1600000

variable {n p : Nat}

theorem L_increment (n p j : Nat) (h : 2 ≤ p) :
    increment n p false j =
    let m := c2 p+(n-p)
    p*tail6 (n-p) m j+6*(p-1)*(4*(n-p)+4*p*j*(n-p)-2*p*j*(m+j)) := by
  unfold increment den gain loss zeroGap edgeCount
  dsimp only
  simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add]
  rw [show p-1=(p-2)+1 by omega]
  grind

theorem L_numerator (hp : 2 ≤ p) (hn : p ≤ n) :
    6*scale p false*score n p false = ((Lvalue n p).num : Rat) := by
  have c := scaled_correction (del:=false) hp hn (by simp)
  have b := Lbase_int hp hn
  have s := scaled_rank (n:=n) (x:=.L p) (show 0 < (p:Int) by omega)
  simp only [Rank.score] at s
  rw [← b, ← outward_L hp hn] at s
  change ((p:Int):Rat) * (6*outward n p false) = _ at s
  simp only [Rat.intCast_natCast] at s
  have e : increment n p false = (fun j => p*tail6 (n-p) (c2 p+(n-p)) j+
      6*(p-1)*(4*(n-p)+4*p*j*(n-p)-2*p*j*(c2 p+(n-p)+j))) :=
    funext (fun j => L_increment n p j hp)
  rw [c,e,Lvalue_full]
  simp only [loss, gain, Bool.false_eq_true,↓reduceIte,Nat.zero_sub,Nat.mul_zero,
    Nat.zero_add, Rat.natCast_add, scale, factor]
  grind

theorem D_numerator (hp : 4 ≤ p) (hn : p ≤ n) :
    6*scale p true*score n p true = ((Dvalue n p).num : Rat) := by
  have h : 2 ≤ p := by omega
  have c := scaled_correction (del:=true) h hn (fun _ => hp)
  have b := Dbase_int hp hn
  have s := scaled_rank (n:=n) (x:=.D p) (show 0 < (p:Int)-2 by omega)
  simp only [Rank.score] at s
  rw [← outward_D hp hn] at s
  have q := congrArg (fun x : Int => (x:Rat)) b
  rw [Rat.intCast_mul, ← s] at q
  change _ = ((p:Int):Rat) * ((((p:Int)-2:Int):Rat) * (6*outward n p true)) at q
  simp only [Rat.intCast_natCast, Rat.intCast_sub, Rat.intCast_ofNat] at q
  rw [c,Dvalue_full]
  simp only [Rat.natCast_add, gain, loss, scale, factor, ↓reduceIte] at q ⊢
  change _ + (((6*(p-2)*((p+3)*(p-2)-(4*(n-p)*(p-2)+2*(n-p))):Nat):Rat)
    + (sumTo (increment n p true) (n-p):Rat)) = _ + (sumTo (increment n p true) (n-p):Rat)
  grind

private theorem unscale {d : Nat} {x : Rat} {a : Fraction} (h : 0 < d) (e : a.den = d)
    (s : 6*(d:Rat)*x = (a.num:Rat)) : x = a.value := by
  unfold Fraction.value
  rw [e,Rat.intCast_natCast,Rat.intCast_natCast,← s,
    show 6*(d:Rat)*x = x*6*(d:Rat) by grind, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr h)),
    Rat.mul_div_cancel (by decide : (6:Rat) ≠ 0)]

theorem HT_L (hp : 2 ≤ p) (hn : p ≤ n)
    (g : Census.Valid (model n p false) (List.finRange n)) :
    Census.HT g = (val n (.L p)).value := by
  rw [HT_formula hp hn (by simp) g]
  have e := L_numerator hp hn
  rw [← den_scale hp] at e
  exact unscale (d:=den p false) (by unfold den; simp; omega) rfl e

theorem HT_D (hp : 4 ≤ p) (hn : p < n)
    (g : Census.Valid (model n p true) (List.finRange n)) :
    Census.HT g = (val n (.D p)).value := by
  have h : 2 ≤ p := by omega
  rw [HT_formula h (by omega) (fun _ => hp) g]
  have e := D_numerator hp (by omega : p ≤ n)
  rw [← den_scale h] at e
  exact unscale (d:=den p true) (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p-2)) rfl e


/-- HT of the actual labelled graph. The fallback at invalid D parameters
    is unreachable under valid or admitted. -/
noncomputable def actual (n : Nat) : Entry → Rat
  | .L p => Census.HT (PathHit.valid (n:=n) (p:=p) (del:=false) (by simp))
  | .D p => if hp : 4 ≤ p then
      Census.HT (PathHit.valid (n:=n) (p:=p) (del:=true) (fun _ => hp)) else 0

theorem actual_eq {i : Entry} (h : Rank.SmallOrder.valid n i = true) :
    actual n i = (val n i).value := by
  cases i with
  | L p =>
    simp [Rank.SmallOrder.valid] at h
    exact HT_L h.1 h.2 _
  | D p =>
    simp [Rank.SmallOrder.valid] at h
    rw [actual,dite_eq_left h.1]
    exact HT_D h.1 h.2 _

theorem legal {i : Entry} (h : admitted n i) : Rank.SmallOrder.valid n i = true := by
  unfold admitted at h
  split at h
  · exact h
  · cases i <;> simp only [entry,Rank.Valid,Rank.Band] at h <;>
      simp [Rank.SmallOrder.valid] <;> omega

/-- Both strict places among the actual candidate graphs and the D maximum.
    Up to 144 every legal parameter is admitted. At larger orders the domain
    is the band n/2 ≤ p ≤ 2n/3 from the structural reduction. -/
theorem actual_ranking (n : Nat) (hn : 6 ≤ n) :
    let w := win n (K n)
    let s := runner n (K n)
    let d := outside n (K n)
    admitted n w ∧ admitted n s ∧ admitted n (.D d) ∧
    actual n s < actual n w ∧
    (∀ i, admitted n i → i ≠ w → i ≠ s → actual n i < actual n s) ∧
    (∀ p, admitted n (.D p) → p ≠ d → actual n (.D p) < actual n (.D d)) := by
  obtain ⟨a,b,c,g,u,v⟩ := unified n hn
  refine ⟨a,b,c,?_,?_,?_⟩
  · rw [actual_eq (legal a),actual_eq (legal b)]
    exact g
  · intro i h e f
    rw [actual_eq (legal h),actual_eq (legal b)]
    exact u i h e f
  · intro p h e
    rw [actual_eq (legal h),actual_eq (legal c)]
    exact v p h e

#print axioms HT_L
#print axioms HT_D
#print axioms actual_ranking
end Lollipop.Graph.PathHit.Correction
