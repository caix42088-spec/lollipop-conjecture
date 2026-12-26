import Init

/-! Shared interface for certificates of the finite resistance recurrence.
    A connected graph at width h has h+1 vertices and C(h+1)-A edges. -/
namespace Lollipop.RecSpec

structure Bound where
  K : Rat
  D : Rat
  M : Rat

def Covers (b : Bound) (K D M : Rat) := K ≤ b.K ∧ D ≤ b.D ∧ M ≤ b.M

structure Table where
  conn : Nat → Nat → Bound
  block : Nat → Nat → Bound

def gap (h A d : Rat) := max (h-A) (h+1-2*(h-d))

def Spectral (h A d K D M : Rat) : Prop :=
  let g := gap h A d
  0 < g →
    g*(K-h) ≤ 2*A ∧
    g*((h+1)*D-2*h) ≤ (h+1)*(h-d)+2*A ∧
    g*((h+1)*M-2) ≤ min (A+3) (2*(h-d)+2)

structure Step (h A d : Rat) (prev : Bound) (K D M row : Rat) : Prop where
  cycleK : 12*K ≤ h*(h+1)*(h+2)
  cycleD : 6*D ≤ h*(h+2)
  cycleM : 4*M ≤ h+1
  dense : (h-A)*M ≤ 2
  chord : 2*h*M ≤ 3*h+A
  flex : ∀ k z : Nat, 2*A < ((k:Rat)+1)*(2*(h+1-z)-k) → 0 < (z:Rat)*(h+1)-2*A →
    let Y := (z:Rat)*(h+1)-2*A
    4*Y*M ≤ 8*(h+2)+min (2*(k:Rat)) ((k:Rat)+2)*Y
  capK : K ≤ h+A*M
  capD : D ≤ h*M
  kir : K ≤ prev.K+row
  dist : D ≤ max (prev.D+M) row
  diam : d*h*(M-prev.M) ≤ h-d+1
  rowK : 2*h*d*row ≤ 2*h*(h+1-d+prev.K)+h*d*(d-1)*prev.M-2*(h-d)*(h-d-1)
  rowM : row ≤ h*M
  rowEdge : row ≤ d+(h-d)*M
  spec : Spectral h A d K D M

structure Valid (t : Table) : Prop where
  edge : Covers (t.conn 1 0) 1 1 1
  full : ∀ {h : Nat}, 2 ≤ h → h ≤ 20 →
    Covers (t.block h 0) h (2*(h:Rat)/(h+1:Rat)) (2/(h+1:Rat))
  direct : ∀ {h A : Nat}, 2 ≤ h → h ≤ 20 → 2*A < h*(h-1) →
    let u := t.block h A
    Covers (t.conn h A) u.K u.D u.M
  cut : ∀ {a b i j : Nat}, 1 ≤ a → a ≤ b → a+b ≤ 20 →
    2*i ≤ a*(a-1) → 2*j ≤ b*(b-1) →
    let u := t.conn a i
    let v := t.conn b j
    Covers (t.conn (a+b) (i+j+a*b))
      (u.K+v.K+b*u.D+a*v.D) (u.D+v.D+max (b*u.M) (a*v.M)) (u.M+v.M)
  step : ∀ {h A d : Nat} {K D M row : Rat}, 2 ≤ h → h ≤ 20 → 0 < A →
    2*A < h*(h-1) → 2 ≤ d → d ≤ h → h-d ≤ A →
    d*(h+1)+2*A ≤ h*(h+1) → 2*(A-(h-d)) ≤ (h-1)*(h-2) →
    Step h A d (t.conn (h-1) (A-(h-d))) K D M row → Covers (t.block h A) K D M

end Lollipop.RecSpec