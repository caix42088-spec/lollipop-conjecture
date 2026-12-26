import RecPrune
import RecReady
import PreciseActual

namespace Lollipop.RecSpec
open Assembly
set_option maxHeartbeats 2800000

def Neg (N e W U z B J m : Rat) : Prop :=
  let v := (2*N+e)*(W-B)-U-z+J
  let s := 2*e*W-(4*e+4*N)*B+2*J
  0<B ∧ 8*B*(2*e*v+s*(2*m)-2*B*(2*m)^2)+(max 0 (s-8*B*m))^2 < 0

def Reject (N h a k d SN sh tn th z m : Rat) : Prop :=
  let Q := 10000^2*a*h
  let p := 6*10000*a*h
  let t := N-h
  let e := h*(h-1)-2*a
  let δ := max 2 (h-a)
  let B := Q*sh-p*(k+t*d)
  let J := Q*th-max (3*Q*δ*h*(h+1)) (3*Q*δ*(h*(h+1)-2*a)+24*h*(k-10000*h)^2)-
    t*max (6*Q*δ*h) (24*a*d^2)
  (4*(k-10000*h) ≤ 10000*a*(h+1) ∧ 4*d ≤ 10000*h*(h+1)) ∧
    Neg N e (Q*SN) (Q*tn) (Q*z) B J m

private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl

private theorem cast_neg {N e W U z B J m : Int} (t : neg N e W U z B J m = true) :
    Neg N e W U z B J m := by
  unfold neg at t
  dsimp only at t
  have c := of_decide_eq_true t
  simp only [← Rat.intCast_lt_intCast] at c
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,
    Rat.intCast_ofNat,cast_max] at c
  exact c

theorem checked_bound {N h a : Nat} (hn : 8 ≤ N) (fit : h ≤ N)
    (hard : PreciseGrid.hard N h a = true) :
    4 ≤ h ∧ h ≤ 20 ∧
    Reject N h a (10000*(numbers.table.block h a).K) (10000*(numbers.table.block h a).D)
      (6*S N N) (6*S N h) (6*Budget.T N N) (6*Budget.T N h) (Medium.cutoff N) (floorU N h a) := by
  simp only [PreciseGrid.hard,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hard
  have l := every_ok all_tests (show N-8 ≤ 23 by omega)
  rw [show N-8+8=N by omega] at l
  have t := every_ok l fit
  rw [ite_eq_right (by omega : ¬h<4)] at t
  have g := List.all_eq_true.mp t a hard.2
  simp only [test,reject,Bool.and_eq_true,decide_eq_true_eq] at g
  have left := g.2.1
  have right := cast_neg g.2.2
  simp only [← Rat.intCast_le_intCast] at left
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_natCast,
    Rat.intCast_ofNat,cast_max] at left right
  rw [Medium.path_eq (Nat.le_refl _),Medium.path_eq fit,Medium.tax_eq (Nat.le_refl _),
    Medium.tax_eq fit] at right
  simp only [Dataset.table,Box.decode,decode_unit]
  exact ⟨hard.1.2,g.1,left,right⟩

variable {N h a K D H W U F G r L z m B J Q : Rat}

private theorem forbid {B v e s j m : Rat}
    (ok : 0<B ∧ 8*B*(2*e*v+s*(2*m)-2*B*(2*m)^2)+(max 0 (s-8*B*m))^2 < 0)
    (lo : 2*m ≤ j) (yes : 0 ≤ 2*e*v+s*j-2*B*j^2) : False := by
  have nn : 0 ≤ j-2*m := by grind
  have le : s-8*B*m ≤ max 0 (s-8*B*m) := by rw [Rat.max_def]; split <;> grind
  have p := Rat.mul_le_mul_of_nonneg_right le nn
  have q := Rat.mul_nonneg (Rat.le_of_lt ok.1) (show
      0 ≤ 2*e*v+s*(2*m)-2*B*(2*m)^2 + max 0 (s-8*B*m)*(j-2*m)-2*B*(j-2*m)^2 by grind)
  have d := Exterior.square (4*B*(j-2*m)-max 0 (s-8*B*m))
  grind

theorem cap_rank (pos : 0 < Q) (rp : 0 < r) (target : z ≤ 6*H)
    (ub : 6*Q*(r*H) ≤ r*(2*(N+L)*(Q*(6*W))-Q*(6*U))-L*(2*(N+L)*B-J))
    (test : Neg N (2*r) (Q*(6*W)) (Q*(6*U)) (Q*z) B J m) :
    L-r < m := by
  by_cases t : L-r < m
  · exact t
  have p := Rat.mul_le_mul_of_nonneg_left target
    (Rat.mul_nonneg (Rat.le_of_lt rp) (Rat.le_of_lt pos))
  apply False.elim
  apply forbid test (j:=2*(L-r)) (by grind)
  grind

private theorem max_mul {x y z : Rat} (p : 0 ≤ x) :
    x*max y z = max (x*y) (x*z) := by
  rw [Rat.max_def,Rat.max_def]
  split
  · have := Rat.mul_le_mul_of_nonneg_left (by assumption : y ≤ z) p; split <;> grind
  · have := Rat.mul_le_mul_of_nonneg_left (by grind : z ≤ y) p; split <;> grind

private theorem fee {δ : Rat} (pa : 0 < a) (ph : 0 < h) (eq : Q = 10000^2*a*h) :
    6*Q*refined h (N-h) (N+L) a δ K D =
    2*(N+L)*(6*10000*a*h)*(10000*K+(N-h)*(10000*D)) -
      max (3*Q*δ*h*(h+1)) (3*Q*δ*(h*(h+1)-2*a)+24*h*(10000*K-10000*h)^2) -
      (N-h)*max (6*Q*δ*h) (24*a*(10000*D)^2) := by
  have qp := Rat.mul_pos pa ph
  have pos : 0 ≤ 6*Q := by grind
  have a₁ : 6*Q*(4*(K-h)^2/a)=24*h*(10000*K-10000*h)^2 := by
    rw [eq,show 6*(10000^2*a*h)=6*10000^2*h*a by grind,Rat.mul_assoc,
      Rat.mul_comm a _,Rat.div_mul_cancel (Rat.ne_of_gt pa)]
    grind
  have a₂ : 6*Q*(4*D^2/h)=24*a*(10000*D)^2 := by
    rw [eq,show 6*(10000^2*a*h)=6*10000^2*a*h by grind,Rat.mul_assoc,
      Rat.mul_comm h _,Rat.div_mul_cancel (Rat.ne_of_gt ph)]
    grind
  have msub (x y z : Rat) : x*(y-z) = x*y-x*z := by grind
  have madd (x y z : Rat) : x*(y+z) = x*y+x*z := by grind
  unfold refined
  rw [msub,madd (6*Q) (max _ _),max_mul pos,
    ← Rat.mul_assoc (6*Q) (N-h),Rat.mul_comm (6*Q) (N-h),Rat.mul_assoc (N-h) (6*Q),
    max_mul pos,madd (6*Q) _ (4*(K-h)^2/a),a₁,a₂]
  unfold Assembly.choose
  rw [show 6*Q*(δ*((h+1)*(h+1-1)/2))=3*Q*δ*h*(h+1) by grind,
      show 6*Q*(δ*((h+1)*(h+1-1)/2-a))=3*Q*δ*(h*(h+1)-2*a) by grind,
      show 6*Q*(δ*h)=6*Q*δ*h by grind]
  rw [eq]
  grind


theorem residual_limit (pa : 0 < a) (ph : 0 < h)
    (er : 2*r=h*(h-1)-2*a) (rp : 0 < r) (target : z ≤ 6*H)
    (bound : 4*(K-h) ≤ a*(h+1) → 4*D ≤ h*(h+1) →
      r*H ≤ r*(2*(N+L)*W-U)-L*(2*(N+L)*F-G-refined h (N-h) (N+L) a (max 2 (h-a)) K D))
    (check : Reject N h a (10000*K) (10000*D) (6*W) (6*F) (6*U) (6*G) z m) :
    L-r < m := by
  obtain ⟨⟨ck,cd⟩,neg⟩ := check
  have b := bound (by grind) (by grind)
  let Q := 10000^2*a*h
  have q := Rat.mul_pos pa ph
  have pos : 0 < Q := by unfold Q; grind
  have le := Rat.mul_le_mul_of_nonneg_left b (by grind : 0≤6*Q)
  rw [← er] at neg
  refine cap_rank pos rp target ?_ neg
  have e := fee (N:=N) (K:=K) (D:=D) (L:=L) (δ:=max 2 (h-a)) pa ph (show Q = 10000^2*a*h from rfl)
  have me := congrArg (fun y : Rat => L*y) e
  unfold Q at *
  grind

#print axioms checked_bound
#print axioms residual_limit
end Lollipop.RecSpec