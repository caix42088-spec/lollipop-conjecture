import RecRow
namespace Lollipop.RecSpec
open Network Local Assembly
variable {V : Type} [DecidableEq V] {E : List (Edge V)}

/-- All the inequalities involving the deleted vertex. Only the
    diameter clause needs an attained maximum. -/
structure DropFacts (con : Connected E) (b : Piece E) (d : Nat) (v : V) (prev : Bound) : Prop where
  kir : Ksum con b ≤ prev.K+Dsum con b v
  dist : ∀ i ∈ b.ports, ∀ M : Rat,
    (∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance con x y ≤ M) →
    Dsum con b i ≤ max (prev.D+M) (Dsum con b v)
  diam : ∀ x ∈ b.ports, ∀ y ∈ b.ports,
    (d:Rat)*width b*(resistance con x y-prev.M) ≤ width b-d+1
  rowK : 2*width b*d*Dsum con b v ≤ 2*width b*(width b+1-d+prev.K)+
    width b*d*((d:Rat)-1)*prev.M-2*(width b-d)*(width b-d-1)
  rowM : ∀ M : Rat, (∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance con x y ≤ M) →
    Dsum con b v ≤ width b*M
  rowEdge : ∀ M : Rat, (∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance con x y ≤ M) →
    Dsum con b v ≤ d+(width b-d)*M

def Prior (V : Type) [DecidableEq V] (t : Table) (h : Nat) : Prop :=
  ∀ {F : List (Edge V)} (con : Connected F), Simple F →
    ∀ (b : Piece F) {k j : Nat}, 1 ≤ k → k < h →
      width b=(k:Rat) → missing b=(j:Rat) → Holds con b (t.conn k j)

def Deletion (V : Type) [DecidableEq V] (t : Table) : Prop :=
  ∀ {E : List (Edge V)} (con : Connected E), Simple E →
    ∀ (b : Piece E) {h A : Nat}, 2 ≤ h → h ≤ 20 → 0 < A →
      width b=(h:Rat) → missing b=(A:Rat) → Atom b → Prior V t h →
      ∃ (d : Nat) (v : V), v ∈ b.ports ∧ 2 ≤ d ∧ d ≤ h ∧ h-d ≤ A ∧
        d*(h+1)+2*A ≤ h*(h+1) ∧ 2*(A-(h-d)) ≤ (h-1)*(h-2) ∧
        (∀ x ∈ b.ports, (d:Rat) ≤ internalDegree b x) ∧
        DropFacts con b d v (t.conn (h-1) (A-(h-d)))

end Lollipop.RecSpec
