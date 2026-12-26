import ShortBand
import BandForest
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool} {N : Nat}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V}
    {bs : List (Piece (edges A vs))} {D : Law} {a : Entry}

theorem shortband_finish (g : Census.Valid A vs) (len : vs.length=N+1) (hn : 25 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D) (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (s : Selected g N b i)
    (one : missing b ≤ 1) (lo : 52*(N:Rat) ≤ 100*width b) (hi : 100*width b ≤ 64*(N:Rat))
    (sp : ((edges A vs).length:Rat)-N-rank b < 6)
    (gap : 1000*(2*((N:Rat)+rank b)*(S N (N-hNat b:Nat)+Ksum g.con b+
        ((N:Rat)-width b)*Dsum g.con b i)-Budget.T N (N-hNat b)-
        deduction (width b) ((N:Rat)-width b) (delta b)-Rank.Near.threshold (N+1)) ≤ 200*(N:Rat)^3) :
    Census.InFamilies A vs (N+1) := by
  have pn := Rat.natCast_le_natCast.mpr hn
  have f : missing b = 0 ∨ missing b = 1 := by
    obtain ⟨k,hk⟩ := missing_count s.atom s.positive s.cap
    have sm : k ≤ 1 := Rat.natCast_le_natCast.mp (by grind)
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> grind
  apply band_forest s len hn high (by grind) (by grind) f _ gap
  obtain ⟨k,hk⟩ := s.integer
  have total := s.total
  have e : (edges A vs).length < N+k+6 := Rat.natCast_lt_natCast.mp (by grind)
  have z : N+k ≤ (edges A vs).length := Rat.natCast_le_natCast.mp (by grind)
  by_cases eq : (edges A vs).length = N+k
  · rw [eq,hk]; grind
  have u := Rat.natCast_le_natCast.mpr (show N+k+1 ≤ (edges A vs).length by omega)
  have v := Rat.natCast_le_natCast.mpr (show (edges A vs).length ≤ N+k+5 by omega)
  obtain ⟨cyc,gain⟩ := shortband_gain s len hn lo hi f
  have tax := shortband_penalty g tr cov mem par full order path s pn cyc (by grind) (by grind)
  have save := Rat.mul_le_mul_of_nonneg_left gain (show 0 ≤ ((edges A vs).length:Rat)-N-rank b by grind)
  have cost := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ ((edges A vs).length:Rat)-N-rank b by grind)
    (Rat.pow_nonneg (n:=3) (Rat.natCast_nonneg (a:=N)))
  have pos := Rat.pow_pos (n:=3) (show 0 < (N:Rat) by grind)
  grind

#print axioms shortband_finish
end Lollipop.Assembly
