import RecStep
namespace Lollipop.RecSpec
set_option maxHeartbeats 2100000

theorem every_ok {f : Nat → Bool} {n i : Nat} (ok : every f n = true) (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => rw [show i=0 by omega]; exact ok
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    by_cases e : i=n+1
    · rw [e];exact ok.1
    exact ih ok.2 (by omega)

theorem cut_sound {a b : Nat} {u v w : Box} (ok : cutTest a b u v w = true) :
    Covers w.decode
      (u.decode.K+v.decode.K+b*u.decode.D+a*v.decode.D)
      (u.decode.D+v.decode.D+max (b*u.decode.M) (a*v.decode.M))
      (u.decode.M+v.decode.M) := by
  unfold cutTest at ok
  obtain ⟨k,d,m⟩ := of_decide_eq_true ok
  have kn := Rat.natCast_le_natCast.mpr k
  have mn := Rat.natCast_le_natCast.mpr m
  have ln := Rat.natCast_le_natCast.mpr
    (show u.d+v.d+b*u.m ≤ w.d by have := Nat.le_max_left (b*u.m) (a*v.m); omega)
  have rn := Rat.natCast_le_natCast.mpr
    (show u.d+v.d+a*v.m ≤ w.d by have := Nat.le_max_right (b*u.m) (a*v.m); omega)
  simp only [Rat.natCast_add,Rat.natCast_mul] at kn mn ln rn
  rw [← decode_unit u.k,← decode_unit v.k,← decode_unit w.k,← decode_unit u.d,← decode_unit v.d] at kn
  rw [← decode_unit u.m,← decode_unit v.m,← decode_unit w.m] at mn
  rw [← decode_unit u.d,← decode_unit v.d,← decode_unit w.d,← decode_unit u.m] at ln
  rw [← decode_unit u.d,← decode_unit v.d,← decode_unit w.d,← decode_unit v.m] at rn
  simp only [Covers,Box.decode]
  rw [Rat.max_def]
  split <;> grind

theorem direct_sound {u v : Box} (ok : directTest u v = true) :
    Covers v.decode u.decode.K u.decode.D u.decode.M := by
  unfold directTest at ok
  obtain ⟨k,d,m⟩ := of_decide_eq_true ok
  have l {a b : Nat} (e : a ≤ b) : unit a ≤ unit b := by
    have x := Rat.natCast_le_natCast.mpr e
    rw [← decode_unit a,← decode_unit b] at x
    grind
  exact ⟨l k,l d,l m⟩

theorem full_sound {h : Nat} {u : Box} (ok : fullTest h u = true) :
    Covers u.decode h (2*(h:Rat)/(h+1:Rat)) (2/(h+1:Rat)) := by
  unfold fullTest at ok
  obtain ⟨k,d,m⟩ := of_decide_eq_true ok
  have kn := Rat.natCast_le_natCast.mpr k
  have dn := Rat.natCast_le_natCast.mpr d
  have mn := Rat.natCast_le_natCast.mpr m
  rw [← decode_unit u.k] at kn
  simp only [Rat.natCast_add,Rat.natCast_mul] at dn mn
  rw [← decode_unit u.d] at dn
  rw [← decode_unit u.m] at mn
  have p : 0 < (h:Rat)+1 := by have := Rat.natCast_nonneg (a:=h); grind
  simp only [Covers,Box.decode]
  refine ⟨by grind,?_,?_⟩ <;> apply Rat.le_of_mul_le_mul_right _ p <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] <;> grind

theorem verified {t : Dataset}
    (edge : Covers (t.table.conn 1 0) 1 1 1)
    (all : ∀ h, 2 ≤ h → h ≤ 20 → ok t h = true) : Valid t.table := by
  have get {h A : Nat} (lo : 2 ≤ h) (hi : h ≤ 20) (size : 2*A < h*(h-1)) :
      directTest (t.block h A) (t.conn h A) = true ∧
      (if A = 0 then fullTest h (t.block h 0)
       else every (fun d => if eligible h A d then
         stepTest h A d (t.conn (h-1) (A-(h-d))) (t.block h A) (t.wit h A d)
       else true) h) = true := by
    have l := all h lo hi
    simp only [ok,Bool.and_eq_true,stepRow] at l
    have a := every_ok l.1 (by omega : A ≤ h*(h-1)/2)
    simp only [ite_eq_left size,Bool.and_eq_true] at a
    exact a
  refine ⟨edge,?_,?_,?_,?_⟩
  · intro h lo hi
    have p := Nat.mul_pos (show 0<h by omega) (show 0<h-1 by omega)
    have c := (get (A:=0) lo hi (by omega)).2
    simp only [↓reduceIte] at c
    exact full_sound c
  · intro h A lo hi size
    exact direct_sound (get lo hi size).1
  · intro a b i j lo ab hi ii jj
    have l := all (a+b) (by omega) hi
    simp only [ok,Bool.and_eq_true,cutRow] at l
    have c := every_ok l.2 (by omega : a ≤ (a+b)/2)
    simp only [ite_eq_right (by omega : ¬ a=0),Nat.add_sub_cancel_left] at c
    have g := every_ok c (by omega : i ≤ a*(a-1)/2)
    exact cut_sound (every_ok g (by omega : j ≤ b*(b-1)/2))
  · intro h A d K D M row lo hi pa size hd dh ha cnt pr f
    have l := (get lo hi size).2
    rw [ite_eq_right (by omega : ¬ A=0)] at l
    have c := every_ok l dh
    rw [ite_eq_left (show eligible h A d from ⟨hd,dh,ha,cnt,pr⟩)] at c
    exact step_sound lo hd dh f c
#print axioms verified
end Lollipop.RecSpec