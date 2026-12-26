import RankLarge

/-! Outward bridge budget, exact merge identity (VII), and a strict
    branching penalty even if the cross-root bonus is paid on every pair. -/
namespace Lollipop.Assembly.Forest
open Local Blocks
set_option maxHeartbeats 2000000

def outwardP (N m j : Rat) : Rat := (2*m*s6 (N+1) j-Q6 N j)/6

theorem outward_zero (N m : Rat) : outwardP N m 0 = 0 := by
  unfold outwardP s6 Q6
  grind

theorem outward_increment (N m a : Rat) :
    outwardP N m (a+1)-outwardP N m a = (a+1)*(N-a)*(2*m-2*a-1) := by
  unfold outwardP s6 Q6
  grind

theorem merge_identity (N m B a b : Rat) :
    outwardP N m (a+b)-outwardP N m a-outwardP N m b-B*a*b =
    a*b*(2*(N-(a+b))*(m-(a+b))-a*b-(N+1)-B) := by
  unfold outwardP s6 Q6
  grind

variable {N m B a b t : Rat}

/-- Uniform version of the two explicit tests used in the finite check. -/
theorem finite_margin (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a+b ≤ t)
    (fit : t ≤ N) (dense : t ≤ m)
    (prod : a*b = 1 ∨ 2 ≤ a*b) (pos : 0 ≤ 2*(N-t)*(m-t)-t^2/4-(N+1)-B) :
    min (2*(N-2)*(m-2)-1-(N+1)-B) (2*(2*(N-t)*(m-t)-t^2/4-(N+1)-B)) ≤
    outwardP N m (a+b)-outwardP N m a-outwardP N m b-B*a*b := by
  rw [merge_identity]
  rcases prod with e|e
  · have x := Rat.mul_nonneg (show 0 ≤ a-1 by grind) (by grind : 0 ≤ b-1)
    have s : a+b=2 := by grind
    rw [e,s,Rat.min_def]
    split <;> grind
  · have q := Rat.mul_nonneg (by grind : 0 ≤ t-a-b) (by grind : 0 ≤ t+a+b)
    have d := Comparison.square (a-b)
    have f := Rat.mul_nonneg (by grind : 0 ≤ t-a-b) (by grind : 0 ≤ N+m-t-a-b)
    have g : 2*(N-t)*(m-t)-t^2/4-(N+1)-B ≤
        2*(N-(a+b))*(m-(a+b))-a*b-(N+1)-B := by grind
    have h := Rat.mul_le_mul_of_nonneg_right e (Rat.le_trans pos g)
    rw [Rat.min_def]
    split <;> grind

private theorem product (ia : IsCount a) (ib : IsCount b) (pa : 0 < a) (pb : 0 < b) :
    1 ≤ a ∧ 1 ≤ b ∧ (a*b=1 ∨ 2 ≤ a*b) := by
  obtain ⟨i,rfl⟩ := ia
  obtain ⟨j,rfl⟩ := ib
  have x := Rat.natCast_pos.mp pa
  have y := Rat.natCast_pos.mp pb
  refine ⟨Rat.natCast_le_natCast.mpr x,Rat.natCast_le_natCast.mpr y,?_⟩
  have q := Nat.mul_pos x y
  rw [← Rat.natCast_mul]
  by_cases e : i*j=1
  · left; rw [e]; rfl
  · right; exact Rat.natCast_le_natCast.mpr (by omega : 2 ≤ i*j)

/-- In particular the case of a lone 1+1 merge needs no separate
    argument about X=0. -/
theorem large_margin (hn : 240 ≤ N) (ht : 0 ≤ t) (small : 25*t ≤ 12*N)
    (count : 268*N^2 < 2000*(m-N)) (bonus : 143*B ≤ 2*(N+1)*N+1716)
    (ia : IsCount a) (ib : IsCount b) (pa : 0 < a) (pb : 0 < b) (hab : a+b ≤ t) :
    260*N^3 < 1000*(outwardP N m (a+b)-outwardP N m a-outwardP N m b-B*a*b) := by
  obtain ⟨la,lb,p⟩ := product ia ib pa pb
  have sq := Comparison.square N
  have q := Rat.mul_nonneg (show 0 ≤ N by grind) (show 0 ≤ N-240 by grind)
  have d := Rat.mul_nonneg (show 0 ≤ N-2*t by grind) (show 0 ≤ N+2*t by grind)
  have f := Rat.mul_nonneg sq (show 0 ≤ N-240 by grind)
  have g := Rat.mul_nonneg sq (show 0 ≤ 12*N-25*t by grind)
  have e := Rat.mul_lt_mul_of_pos_right count (by grind : 0 < N-t)
  have e₂ := Rat.mul_lt_mul_of_pos_right count (by grind : 0 < N-2)
  have c := Comparison.square (N-t)
  have c₂ := Comparison.square (N-2)
  have y : 260*N^3 < 1000*(2*(N-2)*(m-2)-1-(N+1)-B) := by grind
  have x : 130*N^3 < 1000*(2*(N-t)*(m-t)-t^2/4-(N+1)-B) := by grind
  have z := finite_margin (N:=N) (m:=m) (B:=B) la lb hab (by grind) (by grind) p (by grind)
  rw [Rat.min_def] at z
  split at z <;> grind

def mergeValue (N m : Rat) (z : Rat × Rat) :=
  outwardP N m (z.1+z.2)-outwardP N m z.1-outwardP N m z.2

def mergeSize (z : Rat × Rat) := z.1*z.2

theorem total_margin {ms : List (Rat × Rat)} {q : Rat} (ne : ms ≠ []) (nq : 0 ≤ q)
    (cost : ∀ z ∈ ms, q < 1000*(mergeValue N m z-B*z.1*z.2)) :
    q < 1000*(total ms (mergeValue N m)-B*total ms mergeSize) := by
  induction ms with
  | nil => contradiction
  | cons z zs ih =>
    have x := cost z List.mem_cons_self
    rw [cons_total,cons_total]
    unfold mergeSize
    by_cases e : zs=[]
    · subst zs
      simp only [total,List.map_nil,List.sum_nil]
      grind
    · have y := ih e (fun w h => cost w (List.mem_cons_of_mem z h))
      unfold mergeSize at y
      grind

#print axioms merge_identity
#print axioms finite_margin
#print axioms large_margin
end Lollipop.Assembly.Forest
