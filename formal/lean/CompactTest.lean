import MidTest

/-! Each inclusive endpoint carries a rational diameter certificate.
    k and d witness the bound from the number of low-degree vertices. -/
namespace Lollipop.CompactRange
open Medium (S T cutoff)

structure Cell where
  b : Nat
  x : Nat
  y : Nat
  k : Nat
  d : Nat

def good (h b x y k d : Int) : Bool :=
  decide ((b=0 ∧ x=2 ∧ y=h+1) ∨
    (b<h ∧ x=2 ∧ y=h-b) ∨
    (x=3*h+b ∧ y=2*h) ∨
    (2*b < (k+1)*(2*(h+1-d)-k) ∧ 0 < d*(h+1)-2*b ∧
     x=8*(h+2)+min (2*k) (k+2)*(d*(h+1)-2*b) ∧ y=4*(d*(h+1)-2*b)))

def raw (N h a b SN sh tn th z x y : Int) : Bool :=
  let t := N-h
  let d := max 2 (h-b)
  let e := h*(h-1)-2*a
  let B := 2*y*sh-min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y)-t*min (12*h*x) (2*h*(h+2)*y)
  let Y := 2*y*th-6*y*d*(h*(h+1)+2*t*h)
  let v := (2*N+e)*(2*y*SN-B)-2*y*(tn+z)+Y
  let s := 4*y*e*SN-(4*e+4*N)*B+2*Y
  decide (0<B) && (decide (16*B*e*v+(max 0 s)^2 < 0) ||
     decide (a=b ∧ b≤1 ∧ 52*N≤100*h ∧ 100*h≤58*N ∧
       1000*v < 180*12*y*N^3 ∧ 1000*s ≤ -(50*12)*e*y*N^3))

def test (N h a : Nat) (c : Cell) : Bool :=
  good h c.b c.x c.y c.k c.d &&
    raw N h a c.b (S N N) (S N h) (T N N) (T N h) (cutoff N) c.x c.y

def row (N h a : Nat) : List Cell → Bool
 | [] => decide (h*(h-1) ≤ 2*a)
 | c::cs => test N h a c && row N h (c.b+1) cs

def slice (N h : Nat) : List (List Cell) → Bool
 | [] => decide (N < h)
 | bs::css => row N h 0 bs && slice N (h+1) css

def sectionOK (N : Nat) : List (List (List Cell)) → Bool
 | [] => true
 | css::rest => slice N 2 css && sectionOK (N+1) rest
end Lollipop.CompactRange