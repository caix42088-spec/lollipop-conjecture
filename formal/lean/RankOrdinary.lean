import AssemblyOrdinary
import RankConcentrate
import AssemblyMissing
import CoreShape

namespace Lollipop.Assembly
open Network Local Graph Forest Graph.PathHit Graph.PathHit.Correction
set_option maxHeartbeats 3500000

/-- The polynomial part of the deleted-edge score is already enough to
    beat an attachment at a vertex disjoint from the missing edge. -/
theorem ordinary_loss {p t U : Rat} (big : 8 ≤ p) (long : 6 ≤ t)
    (cap : p*U ≤ choose p*(p*(p-1)+2*t)+(p-1)*(2*t+6*p)+p*t*(p-1)^2) :
    6*U < 3*p*(p-1)^2+6*t*(p-1)^2+6*t*(p+1)+12+6*p*t := by
  have d := Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (show 0 ≤ p by grind))
    (show 0 ≤ t-6 by grind)
  apply Rat.lt_of_mul_lt_mul_left (c:=p) _ (by grind)
  unfold choose at cap
  grind

theorem ordinary_score {N p : Nat} {m t U H : Rat} (big : 8 ≤ (p:Rat))
    (long : 6 ≤ t) (size : (N:Rat)+1=(p:Rat)+t)
    (mass : 2*m=(p:Rat)*(p-1)+2*t-2)
    (cap : (p:Rat)*U ≤ choose p*((p:Rat)*(p-1)+2*t)+((p:Rat)-1)*(2*t+6*p)+p*t*((p:Rat)-1)^2)
    (score : H ≤ outwardP N m t+U) :
    H < Rank.value (N+1:Nat) (.D p) := by
  have loss := ordinary_loss big long cap
  have hp : 8 ≤ p := Rat.natCast_le_natCast.mp (by grind)
  have z := scaled_rank (n:=(N+1:Nat)) (x:=.D p) (show 0 < (p:Int)-2 by omega)
  simp only [Rank.score,Rank.Score.num,Rank.W,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] at z
  have e : ((Rank.deleted (N+1:Nat) p:Int):Rat) =
      6*outwardP N m t + 3*p*((p:Rat)-1)^2+6*t*((p:Rat)-1)^2+
      6*t*((p:Rat)+1)+12+6*(p:Rat)*t := by
    unfold Rank.deleted shifted sum6
    dsimp only
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,
      Rat.intCast_ofNat,Rat.intCast_natCast,Rat.natCast_add,show ((1:Nat):Rat)=1 by rfl]
    rw [show (N:Rat)+1-(p:Rat) = t by grind]
    unfold outwardP Blocks.s6 Q6
    rw [mass]
    grind
  have pp : 0 < (p:Rat)-2 := by grind
  have lower : ((Rank.deleted (N+1:Nat) p:Int):Rat) ≤ 6*Rank.value (N+1:Nat) (.D p) := by
    apply Rat.le_of_mul_le_mul_left _ pp
    grind
  grind

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool} {N : Nat}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i r u v : V} {xs : List V}

/-- An ordinary root cannot compete with attaching the same tail at a
    missing-edge endpoint.  The right side is the actual hitting score. -/
theorem Core.ordinary_strict (c : Core g N b i) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (ch : Chain b r xs) (h : Hole b u v) (ru : r ≠ u) (rv : r ≠ v) :
    Census.HT g < actual (N+1) (.D b.ports.length) := by
  obtain ⟨hp,_,_,_,ht⟩ := c.counts
  rw [actual,dite_eq_left (show 4 ≤ b.ports.length by omega)]
  suffices e : Census.HT g < Rank.value (N+1:Nat) (.D b.ports.length) by
    have z := lower_D (p:=b.ports.length) (n:=N+1) (by omega) (by omega)
    exact (fun {a b c : Rat} (ab : a < b) (bc : b ≤ c) => (by grind : a < c)) e (z _)
  have single := c.single len
  have sc := large_root c.1 len c.2.1 high single ch
  obtain ⟨_,big,lo,hi,_⟩ := c
  have size := outside_eq b len
  unfold width at big lo hi size
  let p := (b.ports.length:Rat)
  let t := outside vs b
  let m := ((edges A vs).length:Rat)
  have lp : 8 ≤ p := by unfold p; grind
  have lt : 6 ≤ t := by unfold t; grind
  have tp : t ≤ p := by unfold p t; grind
  have mass : 2*m=p*(p-1)+2*t-2 := by
    have eq := single.rank_eq
    rw [len] at eq
    have miss := h.missing
    unfold choose width at miss
    unfold m p t
    grind
  have slack : 7 ≤ reserve m t := by
    have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ p-8 by grind)
    unfold reserve
    grind
  have cap := h.root_le_poly g.con (simple_edges g) lp
    (vs:=vs) (show 0 ≤ t by grind) tp slack ch.root ru rv
  exact ordinary_score lp lt (by unfold t; grind) mass cap sc

theorem Core.deleted_model (c : Core g N b i) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) (one : missing b=1) :
    Census.IsModel A vs vs.length b.ports.length true := by
  obtain ⟨r,xs,ch⟩ := c.chain len high
  obtain ⟨u,hu,v,hv,ne,core⟩ := one_missing g b one
  by_cases ru : r=u
  · subst r
    apply chain_model g ch hv (Ne.symm ne) true
    intro x hx y hy xy
    have := core x hx y hy xy
    grind
  by_cases rv : r=v
  · subst r
    apply chain_model g ch hu ne true
    intro x hx y hy xy
    simpa using core x hx y hy xy
  have h : Hole b u v := by
    refine ⟨hu,hv,ne,one,?_⟩
    intro x hx y hy xy
    rw [link_eq g b hx hy xy]
    have := core x hx y hy xy
    split <;> split <;> grind
  have lt := c.ordinary_strict len high ch h ru rv
  have cmp : actual (N+1) (.D b.ports.length) ≤ Rank.Near.threshold (N+1) := by
    unfold Rank.Near.threshold
    by_cases eq : b.ports.length = Rank.SmallOrder.outside (N+1) (Rank.SmallOrder.K (N+1))
    · rw [eq]; grind
    have hn := c.counts.2.1
    exact Rat.le_of_lt ((actual_ranking (N+1) (by omega)).2.2.2.2.2 _ c.entries.2 eq)
  grind

#print axioms Core.ordinary_strict
#print axioms Core.deleted_model


end Lollipop.Assembly

