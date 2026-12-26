import CompactTest
import PreciseLive

/-! The finite checks use the sixfold threshold and the same integer path
    sums as the larger ranges. A fine cut uses the strengthened deduction
    (6) on a single missing-edge count. All divisions in the deduction
    are checked by multiplication against the supplied lower bounds. -/
namespace Lollipop.PreciseGrid
open CompactRange (Cell good)
open Medium (S T cutoff)

inductive Cut where
  | stay
  | coarse (c : Cell)
  | fine (c : Cell) (K D p q : Nat)

def negative (N e y SN tn z B J : Int) : Bool :=
  let v := (2*N+e)*(2*y*SN-B)-2*y*(tn+z)+J
  let s := 4*y*e*SN-(4*e+4*N)*B+2*J
  decide (0<B ∧ 16*B*e*v+(max 0 s)^2 < 0)

def coarse (N h a b SN sh tn th z x y : Int) : Bool :=
  let t := N-h
  let d := max 2 (h-b)
  let B := 2*y*sh-min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y)-t*min (12*h*x) (2*h*(h+2)*y)
  let J := 2*y*th-6*y*d*(h*(h+1)+2*t*h)
  negative N (h*(h-1)-2*a) y SN tn z B J

def caps (h a x y K D p q : Int) : Bool :=
  decide (0<a ∧
    min (min (12*(h*y+a*x)) (h*(h+1)*(h+2)*y)) (12*h*y+3*a*y*(h+1)) ≤ K ∧
    min (min (12*h*x) (2*h*(h+2)*y)) (3*h*y*(h+1)) ≤ D ∧
    4*(K-12*y*h) ≤ 12*y*a*(h+1) ∧ 4*D ≤ 12*y*h*(h+1) ∧
    p*a*(12*y) ≤ 4*(K-12*y*h)^2 ∧ q*h*(12*y) ≤ 4*D^2)

def fine (N h a SN sh tn th z x y K D p q : Int) : Bool :=
  let t := N-h
  let d := max 2 (h-a)
  let B := 2*y*sh-K-t*D
  let J := 2*y*th-max (6*y*d*h*(h+1)) (6*y*d*(h*(h+1)-2*a)+p)-t*max (12*y*d*h) q
  caps h a x y K D p q && negative N (h*(h-1)-2*a) y SN tn z B J

def row (N h a : Nat) : List Cut → Bool
  | [] => decide (h*(h-1) ≤ 2*a)
  | .stay::cs => live N h a && row N h (a+1) cs
  | .coarse c::cs => good h c.b c.x c.y c.k c.d &&
      coarse N h a c.b (S N N) (S N h) (T N N) (T N h) (cutoff N) c.x c.y &&
      row N h (c.b+1) cs
  | .fine c K D p q::cs => good h a c.x c.y c.k c.d &&
      fine N h a (S N N) (S N h) (T N N) (T N h) (cutoff N) c.x c.y K D p q &&
      row N h (a+1) cs

def slice (N h : Nat) : List (List Cut) → Bool
  | [] => decide (N < h)
  | bs::css => row N h 0 bs && slice N (h+1) css
end Lollipop.PreciseGrid