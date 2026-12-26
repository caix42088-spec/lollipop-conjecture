import Global
namespace Lollipop.Medium
set_option maxHeartbeats 4000000

def Q (N j : Int) := -3*j^4+4*N*j^3+3*(N+1)*j^2-N*j
def S (N j : Int) := j*(j+1)*(3*N+2-2*j)

def T (N j : Nat) : Int :=
  if 2*j ≤ N+1 then Q N j else Q N (N/2:Nat)+Q N (N-N/2:Nat)-Q N (N-j:Nat)

def cutoff (N : Nat) := Rank.deleted (N+1:Nat) (Census.deleted (N+1))

def test (N h a b : Nat) : Bool :=
  let SN := S N N
  let sh := S N h
  let tn := T N N
  let th := T N h
  let z := cutoff N
  let N : Int := N
  let h : Int := h
  let a : Int := a
  let b : Int := b
  let t := N-h
  let d := max 2 (h-b)
  let e := h*(h-1)-2*a
  let mid := decide (72 ≤ h ∧ b ≤ 4*h)
  let x := if b ≤ h-3 then 2 else if mid then 9*b else 3*h+b
  let y := if b ≤ h-3 then h-b else if mid then 10*h else 2*h
  let B := 2*y*sh-min (12*(h*y+b*x)) (h*(h+1)*(h+2)*y)-t*min (12*h*x) (2*h*(h+2)*y)
  let Y := 2*y*th-6*y*d*(h*(h+1)+2*t*h)
  let v := (2*N+e)*(2*y*SN-B)-2*y*(tn+z)+Y
  let s := 4*y*e*SN-(4*e+4*N)*B+2*Y
  decide (0<B) && (decide (16*B*e*v+(max 0 s)^2 < 0) ||
     decide (a=b ∧ b≤1 ∧ 55*N≤100*h ∧ 100*h≤57*N ∧
       1000*v < 160*12*y*N^3 ∧ 1000*s ≤ -(55*12)*e*y*N^3))

def row (N h a : Nat) : List Nat → Bool
 | [] => decide (h*(h-1) ≤ 2*a)
 | b::bs => test N h a b && row N h (b+1) bs

def slice (N h : Nat) : List (List Nat) → Bool
 | [] => decide (143 < h)
 | bs::css => row N h 0 bs && slice N (h+1) css

def sectionOK (N : Nat) : List (List (List Nat)) → Bool
 | [] => true
 | css::rest => slice N (N/3+1) css && sectionOK (N+1) rest
end Lollipop.Medium
