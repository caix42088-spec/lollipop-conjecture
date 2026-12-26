import NinePenalty
import RecJoin
import RecReady
namespace Lollipop.RecSpec
open Network Local Assembly Graph Blocks
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

private def debit (N : Nat) (m : Rat) :=
  if N=8 then 100*(24*m-20) else (Residual.factor N:Rat)*m*N

private def below (N h A : Nat) : Prop :=
  let m := (N:Rat) + Assembly.choose h - A + 1
  let u := numbers.table.block h A
  100*(2*m*(S N N-surplus N h u.K u.D) - Budget.T N N +
      (Budget.T N h - deduction h ((N:Rat)-h) (max 2 ((h:Rat)-A)))) - debit N m <
      100*(Short.target N).value

private theorem three {N h A : Nat}
    (cases : (N=8 ∧ h=4 ∧ A=2) ∨ ((N=8 ∨ N=9) ∧ h=5 ∧ A=3)) : below N h A := by
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl|rfl,rfl,rfl⟩ <;> unfold below <;> decide +kernel

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {D : Law} {a : Entry} {N : Nat}

theorem no_extra (drop : Deletion V numbers.table)
    (g : Census.Valid A vs) (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    {bs : List (Piece (edges A vs))} {b : Piece (edges A vs)} {i : V}
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Assembly.Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D) (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (s : Selected g N b i) (one : ((edges A vs).length:Rat)-N-rank b=1)
    (cases : (N=8 ∧ hNat b=4 ∧ missing b=2) ∨
      ((N=8 ∨ N=9) ∧ hNat b=5 ∧ missing b=3)) : False := by
  obtain ⟨z,eq⟩ := missing_count s.atom s.positive s.cap
  have entries : (N=8 ∧ hNat b=4 ∧ z=2) ∨ ((N=8 ∨ N=9) ∧ hNat b=5 ∧ z=3) := by
    have c₂ : missing b=2 → z=2 := fun e => Rat.natCast_inj.mp (by rw [← eq,e];rfl)
    have c₃ : missing b=3 → z=3 := fun e => Rat.natCast_inj.mp (by rw [← eq,e];rfl)
    grind
  have cert := three entries
  dsimp only [below] at cert
  have width_eq := width_count s.atom
  have bound := block valid_numbers drop g.con (simple_edges g) b (by omega) (by omega)
    width_eq eq s.atom
  have m : (N:Rat)+Assembly.choose (hNat b)-z+1 = ((edges A vs).length:Rat) := by
    unfold missing at eq
    rw [width_eq] at eq
    grind
  rw [m] at cert
  have tax :
      100*Census.HT g ≤ 100*(2*((edges A vs).length:Rat)*
        (S N N-surplus N (width b) (Ksum g.con b) (Dsum g.con b i))-
          Budget.T N N+(Budget.T N (hNat b)-deduction (width b) ((N:Rat)-width b) (delta b))) -
      debit N (edges A vs).length := by
    by_cases h : N=8
    · subst N
      have q := Nine.paid g tr cov mem par full order path s one
      rw [debit,ite_eq_left rfl]
      grind
    have e : N=9 := by omega
    have j : hNat b=5 := by omega
    have k : z=3 := by omega
    have dense : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat) := by
      rw [e]
      rw [e,j,k] at m; unfold Assembly.choose at m;grind
    have fifteen : 15 ≤ ((edges A vs).length:Rat) := by
      rw [e,j,k] at m; unfold Assembly.choose at m;grind
    have r := residual_penalty g tr cov mem par full order path s (by omega) dense
      (.inr (.inl ⟨e,by grind,fifteen⟩)) (by grind) (by grind)
    dsimp only at r
    rw [one,Rat.mul_one] at r
    rw [debit,ite_eq_right h]
    exact r
  rw [show delta b = max 2 (width b-missing b) by rfl,width_eq,eq] at tax
  have a : (hNat b:Rat) ≤ N := width_eq ▸ s.fit
  have x := bound.kir
  have y := Rat.mul_le_mul_of_nonneg_left (bound.row i s.root)
    (show 0 ≤ (N:Rat)-hNat b by grind)
  have cmp : surplus N (hNat b) (numbers.table.block (hNat b) z).K
      (numbers.table.block (hNat b) z).D ≤
      surplus N (hNat b) (Ksum g.con b) (Dsum g.con b i) := by unfold surplus;grind
  have u := Rat.mul_le_mul_of_nonneg_left cmp (Rat.natCast_nonneg (a:=(edges A vs).length))
  rw [Short.target_eq N (by omega)] at high
  grind

#print axioms no_extra
end Lollipop.RecSpec
