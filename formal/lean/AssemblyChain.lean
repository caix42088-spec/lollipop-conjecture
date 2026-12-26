/-
  A labelled path leaving the chosen core. Edges are checked in the
  original list, independently of their recorded orientation.
-/
import AssemblyForest
import AssemblyCycle
namespace Lollipop.Assembly.Forest
open Network Local
set_option maxHeartbeats 1800000
variable {V : Type} {E : List (Edge V)} {b : Piece E}

def Steps (E : List (Edge V)) : V → List V → Prop
  | _, [] => True
  | x, y::ys => Adj E x y ∧ Steps E y ys

def consecutive (r : V) (xs : List V) (x y : V) : Prop :=
  ∃ l tail, (r::xs = l++x::y::tail ∨ r::xs = l++y::x::tail)

structure Chain (b : Piece E) (r : V) (xs : List V) : Prop where
  root : r ∈ b.ports
  distinct : xs.Nodup
  outside : ∀ x ∈ xs, x ∉ b.ports
  full : ∀ x, x ∈ b.ports ∨ x ∈ xs
  steps : Steps E r xs
  only : ∀ x y, Adj E x y → (x ∈ b.ports ∧ y ∈ b.ports) ∨ consecutive r xs x y

variable {r x y : V} {xs : List V}

theorem consecutive.swap (h : consecutive r xs x y) : consecutive r xs y x := by
  obtain ⟨l,t,e⟩ := h
  exact ⟨l,t,e.symm⟩

theorem consecutive.push (a : V) (h : consecutive r xs x y) : consecutive a (r::xs) x y := by
  obtain ⟨l,t,e⟩ := h
  exact ⟨a::l,t,e.imp (congrArg (List.cons a)) (congrArg (List.cons a))⟩

structure Limb (b : Piece E) (r : V) (xs : List V) : Prop where
  nd : (r::xs).Nodup
  members : ∀ x, x ∈ b.ports ↔ x ∈ r::xs
  steps : Steps E r xs
  only : ∀ x ∈ b.ports, ∀ y ∈ b.ports, Adj E x y → consecutive r xs x y

theorem limb_empty [DecidableEq V] (simple : Simple E) (hr : r ∈ b.ports) (zero : width b = 0) :
    Limb b r [] := by
  have eq (x : V) (hx : x ∈ b.ports) : x = r := by
    apply Classical.byContradiction
    intro h
    have := Rat.natCast_le_natCast.mpr (distinct_two hx hr h)
    unfold width at zero
    grind
  refine ⟨by simp,?_,trivial,?_⟩
  · intro x
    simp only [List.mem_singleton]
    exact ⟨eq x,fun h => h.symm ▸ hr⟩
  · intro x hx y hy h
    have q : x = y := (eq x hx).trans (eq y hy).symm
    rcases h with h|h
    · exact False.elim (simple.1 _ h q)
    · exact False.elim (simple.1 _ h q.symm)
end Lollipop.Assembly.Forest
