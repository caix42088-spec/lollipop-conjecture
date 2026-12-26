import ShorterAlgebra
namespace Lollipop.Shorter
open Medium (S T cutoff)
set_option maxHeartbeats 3200000

private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl
private theorem cast_min (a b : Int) : ((min a b:Int):Rat) = min (a:Rat) (b:Rat) := by
  simp only [Int.min_def,Rat.min_def,Rat.intCast_le_intCast]; split <;> rfl

private theorem cast_check {N h a b y e B v s : Int}
    (c : 0<B ∧ (16*B*e*v+(max 0 s)^2 < 0 ∨
     (a=b ∧ b≤1 ∧ 54*N≤100*h ∧ 100*h≤57*N ∧
       1000*v < 163*12*y*N^3 ∧ 1000*s ≤ -(109*6)*e*y*N^3))) :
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

def Choice (h b x y : Rat) :=
  (b=0 ∧ x=2 ∧ y=h+1) ∨
  (b≤h-3 ∧ x=2 ∧ y=h-b) ∨
  (h-3≤b ∧ 32≤h ∧ b≤4*h ∧ x=9*b ∧ y=10*h) ∨
  (x=3*h+b ∧ y=2*h)

private def raw (N h a b SN sh tn th z x y : Int) : Bool :=
  let t := N-h
  let d := max 2 (h-b)
  let e := h*(h-1)-2*a
  let B := 2*y*sh-min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y)-t*min (12*h*x) (2*h*(h+2)*y)
  let Y := 2*y*th-6*y*d*(h*(h+1)+2*t*h)
  let v := (2*N+e)*(2*y*SN-B)-2*y*(tn+z)+Y
  let s := 4*y*e*SN-(4*e+4*N)*B+2*Y
  decide (0<B) && (decide (16*B*e*v+(max 0 s)^2 < 0) ||
     decide (a=b ∧ b≤1 ∧ 54*N≤100*h ∧ 100*h≤57*N ∧
       1000*v < 163*12*y*N^3 ∧ 1000*s ≤ -(109*6)*e*y*N^3))

private theorem cast_raw {N h a b SN sh tn th z x y : Int}
    (t : raw N h a b SN sh tn th z x y = true) : Data N h a b z SN sh tn th x y := by
  unfold raw at t
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
  have c := cast_check (N:=N) (h:=h) (a:=a) (b:=b) (y:=y) (e:=h*(h-1)-2*a) t
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,cast_min,cast_max,
      Rat.intCast_ofNat] at c
  exact c

theorem cast_data {N h a b : Nat} (t : test N h a b = true) :
    ∃ x y, Choice h b x y ∧ Data N h a b (cutoff N) (S N N) (S N h) (T N N) (T N h) x y := by
  let H := (h:Int)
  let q := (b:Int)
  let x : Int := if q = 0 then 2 else if q ≤ H-3 then 2 else if decide (32≤H ∧ q≤4*H) then 9*q else 3*H+q
  let y : Int := if q = 0 then H+1 else if q ≤ H-3 then H-q else if decide (32≤H ∧ q≤4*H) then 10*H else 2*H
  refine ⟨x,y,?_,?_⟩
  · unfold Choice x y
    split
    · left
      have e : q = 0 := by assumption
      have b₀ : b = 0 := by unfold q at e; omega
      simp only [b₀,H,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_ofNat]
      grind
    right
    split
    · left; simp only [Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat,H,q]
      have z := Rat.intCast_le_intCast.mpr (show q≤H-3 by assumption)
      simp only [Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat,H,q] at z
      grind
    · split
      · right;left
        have i := of_decide_eq_true (show decide (32≤H ∧ q≤4*H)=true by assumption)
        have l := Rat.intCast_le_intCast.mpr i.1
        have u := Rat.intCast_le_intCast.mpr i.2
        have v := Rat.intCast_le_intCast.mpr (show H-3 ≤ q by omega)
        simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,H,q] at l u v ⊢
        grind
      · right;right
        simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,H,q]
        grind
  · have u := cast_raw (N:=N) (h:=h) (a:=a) (b:=b) (SN:=S N N) (sh:=S N h)
      (tn:=T N N) (th:=T N h) (z:=cutoff N) (x:=x) (y:=y) t
    simp only [Rat.intCast_natCast] at u
    exact u

#print axioms cast_data
end Lollipop.Shorter
