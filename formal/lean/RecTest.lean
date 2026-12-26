import RecSpec
namespace Lollipop.RecSpec
set_option maxHeartbeats 2000000

structure Box where
  k : Nat
  d : Nat
  m : Nat
  deriving Inhabited

structure Witness where
  m : Nat
  r : Nat
  i : Nat
  z : Nat
  deriving Inhabited

structure Dataset where
  conn : Nat → Nat → Box
  block : Nat → Nat → Box
  wit : Nat → Nat → Nat → Witness

def unit (x : Nat) := (x:Rat)/10000
def Box.decode (z : Box) : Bound := ⟨unit z.k, unit z.d, unit z.m⟩
def Dataset.table (t : Dataset) : Table :=
  ⟨fun h a => (t.conn h a).decode,fun h a => (t.block h a).decode⟩

def cutTest (a b : Nat) (u v w : Box) :=
  decide (u.k+v.k+b*u.d+a*v.d ≤ w.k ∧
    u.d+v.d+max (b*u.m) (a*v.m) ≤ w.d ∧ u.m+v.m ≤ w.m)

def directTest (u v : Box) := decide (u.k ≤ v.k ∧ u.d ≤ v.d ∧ u.m ≤ v.m)

def fullTest (h : Nat) (w : Box) := decide (10000*h ≤ w.k ∧
  20000*h ≤ (h+1)*w.d ∧ 20000 ≤ (h+1)*w.m)

def mTest (h A d m₀ m i z : Int) : Bool :=
  let g := max (h-A) (h+1-2*(h-d))
  let Y := z*(h+1)-2*A
  decide (10000*(h+1) ≤ 4*m ∨
    (0 < h-A ∧ 20000 ≤ (h-A)*m) ∨
    10000*(3*h+A) ≤ 2*h*m ∨
    10000*(h-d+1) ≤ d*h*(m-m₀) ∨
    (0 < g ∧ 10000*min (A+3) (2*(h-d)+2) ≤ g*((h+1)*m-20000)) ∨
    (2*A < (i+1)*(2*(h+1-z)-i) ∧ 0 < Y ∧
      10000*(8*(h+2)+min (2*i) (i+2)*Y) ≤ 4*Y*m))

def rTest (h d k₀ m₀ m r : Int) : Bool :=
  decide (h*m ≤ r ∨ 10000*d+(h-d)*m ≤ r ∨
    2*h*(10000*(h+1-d)+k₀)+h*d*(d-1)*m₀-20000*(h-d)*(h-d-1) ≤ 2*h*d*r)

def kTest (h A k₀ m r k : Int) : Bool :=
  decide (10000*h*(h+1)*(h+2) ≤ 12*k ∨ k₀+r ≤ k ∨ 10000*h+A*m ≤ k)

def dTest (h A d d₀ m r v : Int) : Bool :=
  let g := max (h-A) (h+1-2*(h-d))
  decide (10000*h*(h+2) ≤ 6*v ∨ h*m ≤ v ∨ (d₀+m ≤ v ∧ r ≤ v) ∨
    (0 < g ∧ 10000*((h+1)*(h-d)+2*A) ≤ g*((h+1)*v-20000*h)))

def stepTest (h A d : Nat) (u v : Box) (w : Witness) : Bool :=
  decide (w.m ≤ v.m) && mTest h A d u.m w.m w.i w.z && rTest h d u.k u.m w.m w.r &&
  kTest h A u.k w.m w.r v.k && dTest h A d u.d w.m w.r v.d

def every (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && every f n

def eligible (h A d : Nat) : Prop :=
  2 ≤ d ∧ d ≤ h ∧ h-d ≤ A ∧ d*(h+1)+2*A ≤ h*(h+1) ∧ 2*(A-(h-d)) ≤ (h-1)*(h-2)
instance (h A d : Nat) : Decidable (eligible h A d) := by unfold eligible; infer_instance

def stepRow (t : Dataset) (h : Nat) :=
  every (fun A => if 2*A < h*(h-1) then
    directTest (t.block h A) (t.conn h A) &&
      (if A = 0 then fullTest h (t.block h 0)
       else every (fun d => if eligible h A d then
         stepTest h A d (t.conn (h-1) (A-(h-d))) (t.block h A) (t.wit h A d)
       else true) h)
    else true) (h*(h-1)/2)

def cutRow (t : Dataset) (h : Nat) :=
  every (fun a => if a = 0 then true else
    let b := h-a
    every (fun i =>
      every (fun j => cutTest a b (t.conn a i) (t.conn b j) (t.conn h (i+j+a*b)))
        (b*(b-1)/2)) (a*(a-1)/2)) (h/2)

def ok (t : Dataset) (h : Nat) := stepRow t h && cutRow t h

end Lollipop.RecSpec