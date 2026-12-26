import PreciseTest
import CompactConnect
namespace Lollipop.PreciseGrid
open CompactRange (Choice good)
open Medium (S T cutoff lowerB upperY)
set_option maxHeartbeats 2500000

private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl
private theorem cast_min (a b : Int) : ((min a b:Int):Rat) = min (a:Rat) (b:Rat) := by
  simp only [Int.min_def,Rat.min_def,Rat.intCast_le_intCast]; split <;> rfl

theorem cast_good {h a x y k d : Nat} (t : good h a x y k d = true) :
    Choice h a x y := by
  unfold good at t
  have g := of_decide_eq_true t
  simp only [← Rat.intCast_lt_intCast,← Rat.intCast_inj] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,cast_min,
    Rat.intCast_ofNat] at g
  exact ⟨k,d,g⟩

def Rejected (N e y SN tn z B J : Rat) : Prop :=
  let v := (2*N+e)*(2*y*SN-B)-2*y*(tn+z)+J
  let s := 4*y*e*SN-(4*e+4*N)*B+2*J
  0<B ∧ 16*B*e*v+(max 0 s)^2 < 0

def Caps (h a x y K D p q : Rat) : Prop :=
    0<a ∧
    min (min (12*(h*y+a*x)) (h*(h+1)*(h+2)*y)) (12*h*y+3*a*y*(h+1)) ≤ K ∧
    min (min (12*h*x) (2*h*(h+2)*y)) (3*h*y*(h+1)) ≤ D ∧
    4*(K-12*y*h) ≤ 12*y*a*(h+1) ∧ 4*D ≤ 12*y*h*(h+1) ∧
    p*a*(12*y) ≤ 4*(K-12*y*h)^2 ∧ q*h*(12*y) ≤ 4*D^2

def Fine (N h a SN sh tn th z x y K D p q : Rat) : Prop :=
  let t := N-h
  let d := max 2 (h-a)
  let B := 2*y*sh-K-t*D
  let J := 2*y*th-max (6*y*d*h*(h+1)) (6*y*d*(h*(h+1)-2*a)+p)-t*max (12*y*d*h) q
  Caps h a x y K D p q ∧ Rejected N (h*(h-1)-2*a) y SN tn z B J

private theorem cast_negative {N e y SN tn z B J : Int}
    (h : negative N e y SN tn z B J = true) : Rejected N e y SN tn z B J := by
  unfold negative at h
  dsimp only at h
  have g := of_decide_eq_true h
  simp only [← Rat.intCast_lt_intCast] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,cast_max,
    Rat.intCast_ofNat] at g
  exact g

private theorem cast_caps {h a x y K D p q : Int}
    (t : caps h a x y K D p q = true) : Caps h a x y K D p q := by
  unfold caps at t
  have g := of_decide_eq_true t
  simp only [← Rat.intCast_lt_intCast,← Rat.intCast_le_intCast] at g
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,cast_min,
    Rat.intCast_ofNat] at g
  exact g

variable {N h a b x y k d K D p q : Nat}

theorem cast_coarse (fit : h ≤ N)
    (t : coarse N h a b (S N N) (S N h) (T N N) (T N h) (cutoff N) x y = true) :
    Rejected N ((h:Rat)*((h:Rat)-1)-2*a) y (6*Assembly.S N N) (6*Budget.T N N) (cutoff N)
      (lowerB N h b (6*Assembly.S N h) x y) (upperY N h b (6*Budget.T N h) y)
      := by
  unfold coarse at t
  dsimp only at t
  have r := cast_negative t
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,cast_min,cast_max,
    Rat.intCast_ofNat,Rat.intCast_natCast] at r
  rw [Medium.path_eq (Nat.le_refl _),Medium.path_eq fit,Medium.tax_eq (Nat.le_refl _),
    Medium.tax_eq fit] at r
  exact r

theorem cast_fine (fit : h ≤ N)
    (t : fine N h a (S N N) (S N h) (T N N) (T N h) (cutoff N) x y K D p q = true) :
    Fine N h a (6*Assembly.S N N) (6*Assembly.S N h) (6*Budget.T N N) (6*Budget.T N h)
      (cutoff N) x y K D p q := by
  simp only [fine,Bool.and_eq_true] at t
  have l := cast_caps t.1
  have r := cast_negative t.2
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,cast_max,
    Rat.intCast_ofNat,Rat.intCast_natCast] at l r
  rw [Medium.path_eq (Nat.le_refl _),Medium.path_eq fit,Medium.tax_eq (Nat.le_refl _),
    Medium.tax_eq fit] at r
  exact ⟨l,r⟩

#print axioms cast_coarse
#print axioms cast_fine
end Lollipop.PreciseGrid