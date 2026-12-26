import RankChain
import AssemblyRoute

namespace Lollipop.Assembly.Forest
open Network Local
set_option maxHeartbeats 1800000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {vs xs : List V}
  {r i j : V}

theorem chain_project (step : Steps E r xs) (ext : ∀ x ∈ xs, x ∉ b.ports) :
    ∀ x ∈ xs, b.proj x = b.proj r := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,c⟩ := step
    have ne : b.proj x ≠ x := fun e => ext x List.mem_cons_self (e ▸ b.port x)
    have eq : b.proj x = b.proj r := by
      rcases a with a|a
      · have f := b.retract _ a; simp only at f; grind
      · have f := b.retract _ a; simp only at f; grind
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · subst y; exact eq
    · exact (ih c (fun u h => ext u (List.mem_cons_of_mem _ h)) _ e).trans eq

variable [DecidableEq V]

theorem chain_extras (single : Single vs b) (ch : Chain b r xs)
    (hi : i ∈ b.ports) (ne : i ≠ r) : extras vs b i = 0 := by
  have eq : mass vs b i = total vs (fun x => mark i x * 1) := by
    apply sum_congr
    intro x _
    rcases ch.full x with h|h
    · rw [b.fixes _ h]
      unfold mark
      split <;> split <;> grind
    · rw [chain_project ch.steps ch.outside x h, b.fixes r ch.root]
      have nx : i ≠ x := by intro e; subst x; exact ch.outside i h hi
      simp [mark,Ne.symm ne,nx]
  unfold extras
  rw [eq,mark_sum _ single.nd i (fun _ => 1),ite_eq_left (single.full i)]
  grind

theorem chain_average (single : Single vs b) (ch : Chain b r xs) (f : V → Rat) :
    total b.ports (fun j => extras vs b j*f j) = outside vs b*f r := by
  rw [Rat.mul_comm,← sum_extras vs b,← total_scalar]
  apply sum_congr
  intro j hj
  by_cases ne : j=r
  · rw [ne,Rat.mul_comm]
  rw [chain_extras single ch hj ne]
  grind

theorem chain_time (con : Connected E) (single : Single vs b) (ch : Chain b r xs)
    (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    hittingTime con i j = concentrated con b (outside vs b) r i j := by
  rw [actual_response con single hi hj]
  unfold response concentrated
  rw [chain_average single ch (voltage con i j)]
  grind

theorem chain_charge (con : Connected E) (single : Single vs b)
    (ch : Chain b r xs) (γ : Rat) : charge con vs b γ = rootScore con vs b γ r := by
  let H := concentrated con b (outside vs b) r
  have inner_eq : inner con b = pairs (W H) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold W H
    rw [chain_time con single ch hi hj,chain_time con single ch hj hi]
  have lin_eq : linear con vs b γ = outside vs b*column b γ H r := by
    unfold linear
    rw [chain_average single ch (column b γ (hittingTime con))]
    congr 1
    apply sum_congr
    intro i hi
    unfold mixed H
    rw [chain_time con single ch hi ch.root,chain_time con single ch ch.root hi]
  have outer_eq : outer con vs b = 0 := by
    have e : outer con vs b = pairs (fun _ _ => 0) b.ports := by
      apply pair_eq_on
      intro i hi j hj
      by_cases x : i=r
      · by_cases y : j=r
        · subst i; subst j
          rw [Wdiag (hittingTime con) (hittingTime_equation con)]
          grind
        · rw [chain_extras single ch hj y]; grind
      · rw [chain_extras single ch hi x]; grind
    rw [e]
    have h := pair_constant b.ports 0
    grind
  unfold charge
  rw [inner_eq,lin_eq,outer_eq,Rat.add_zero]
  rfl


open Graph
theorem large_root {A : V → V → Bool} {g : Census.Valid A vs} {N : Nat}
    {b : Piece (edges A vs)} {i : V}
    (s : Selected g N b i) (len : vs.length=N+1) (big : 144 ≤ width b)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (single : Single vs b) (ch : Chain b r xs) :
    let m := ((edges A vs).length:Rat)
    let t := outside vs b
    Census.HT g ≤ outwardP N m t + rootScore g.con vs b (reserve m t) r := by
  obtain ⟨bs,a⟩ := large_bill s len big high single
  have e := a.bill.exactCost
  have cap := route_bound g.con g.nd g.full b bs _ a.cover a.advantage
  rw [chain_charge g.con single ch] at cap
  change Census.HT g ≤ _ at cap
  change total bs (routed (hittingTime g.con) vs)+0 = _ at e
  rw [Rat.add_zero] at e
  rw [e] at cap
  exact cap

#print axioms chain_charge
#print axioms large_root
end Lollipop.Assembly.Forest
