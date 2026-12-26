import CompactAlgebra
namespace Lollipop.CompactRange
open Medium (S T cutoff)
set_option maxHeartbeats 3200000

private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl
private theorem cast_min (a b : Int) : ((min a b:Int):Rat) = min (a:Rat) (b:Rat) := by
  simp only [Int.min_def,Rat.min_def,Rat.intCast_le_intCast]; split <;> rfl

private theorem cast_check {N h a b y e B v s : Int}
    (c : 0<B ∧ (16*B*e*v+(max 0 s)^2 < 0 ∨
     (a=b ∧ b≤1 ∧ 52*N≤100*h ∧ 100*h≤58*N ∧
       1000*v < 180*12*y*N^3 ∧ 1000*s ≤ -(50*12)*e*y*N^3))) :
    Checks N h a b y e B v s := by
  simp only [← Rat.intCast_le_intCast,← Rat.intCast_lt_intCast,← Rat.intCast_inj] at c
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_neg,cast_max,
    Rat.intCast_ofNat] at c
  exact c

def Data (N h a b Z W F U G x y : Rat) : Prop :=
  let t := N-h
  let d := max 2 (h-b)
  let e := h*(h-1)-2*a
  let B := 2*y*F-min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y)-t*min (12*h*x) (2*h*(h+2)*y)
  let Y := 2*y*G-6*y*d*(h*(h+1)+2*t*h)
  let v := (2*N+e)*(2*y*W-B)-2*y*(U+Z)+Y
  let s := 4*y*e*W-(4*e+4*N)*B+2*Y
  Checks N h a b y e B v s

def Choice (h b x y : Rat) := ∃ k d : Nat,
  (b=0 ∧ x=2 ∧ y=h+1) ∨
  (b<h ∧ x=2 ∧ y=h-b) ∨
  (x=3*h+b ∧ y=2*h) ∨
  (2*b < ((k:Rat)+1)*(2*(h+1-d)-k) ∧ 0 < (d:Rat)*(h+1)-2*b ∧
    x=8*(h+2)+min (2*(k:Rat)) ((k:Rat)+2)*((d:Rat)*(h+1)-2*b) ∧ y=4*((d:Rat)*(h+1)-2*b))

private theorem cast_good {h : Nat} {c : Cell} (t : good h c.b c.x c.y c.k c.d = true) :
    Choice h c.b c.x c.y := by
  unfold good at t
  have g := of_decide_eq_true t
  simp only [← Rat.intCast_lt_intCast,← Rat.intCast_inj] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,cast_min,
    Rat.intCast_ofNat] at g
  exact ⟨c.k,c.d,g⟩

private theorem cast_raw {N h a b SN sh tn th z x y : Int}
    (t : raw N h a b SN sh tn th z x y = true) : Data N h a b z SN sh tn th x y := by
  unfold raw at t
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
  have c := cast_check (N:=N) (h:=h) (a:=a) (b:=b) (y:=y) (e:=h*(h-1)-2*a) t
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,cast_min,cast_max,
      Rat.intCast_ofNat] at c
  exact c

theorem cast_data {N h a : Nat} {c : Cell} (t : test N h a c = true) :
    ∃ x y, Choice h c.b x y ∧ Data N h a c.b (cutoff N) (S N N) (S N h) (T N N) (T N h) x y := by
  simp only [test,Bool.and_eq_true] at t
  obtain ⟨u,v⟩ := t
  refine ⟨c.x,c.y,cast_good (h:=h) (c:=c) u,?_⟩
  have z := cast_raw v
  simp only [Rat.intCast_natCast] at z
  exact z

#print axioms cast_data
end Lollipop.CompactRange