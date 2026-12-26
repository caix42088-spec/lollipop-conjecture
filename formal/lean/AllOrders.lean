import RootClose
import RecExtra
import Through33
import BaseCases

/-!
The finite proof for orders 9..32, joined to the small censuses and the
unbounded proof. The final conclusion assumes only n ≥ 6.
-/
namespace Lollipop.Census
open Assembly Graph Graph.PathHit.Correction Rank.SmallOrder Network
set_option maxHeartbeats 3000000
variable {n N : Nat}

theorem remaining {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    (g : Valid A vs) (len : vs.length=N+1) (hn : 8 ≤ N) (up : N≤31)
    (high : Rank.Near.threshold (N+1) ≤ HT g) : InFamilies A vs (N+1) := by
  obtain ⟨D,par,order,path,bs,a,tr,cov,full,_,_,_,b,hb,i,p⟩ := short_precise g len hn high
  have s := p.selected
  obtain ⟨f,hf,l⟩ := PreciseGrid.range_control p hn (by omega) high
  rcases PreciseGrid.split_live l with ⟨sm,ok⟩|⟨_,_,two,hard⟩
  · have one : missing b ≤ 1 := by rw [hf];exact Rat.natCast_le_natCast.mpr sm
    refine tiny_forest g len hn (by omega) high par s one ?_ ?_
    · by_cases h : N=8
      · subst N;exact nine_penalty g tr cov hb par full order path s high one
      exact (tiny_no_extra g (by omega) (by omega) high tr cov hb par full order path s one).2
    rw [hf,Budget.lift_cast]
    exact ok
  have del : RecSpec.Deletion V RecSpec.numbers.table := RecSpec.Drop.deletion V RecSpec.numbers.table
  obtain ⟨sm,h⟩ := RecSpec.range_control del p hn high hf two hard
  have few := RecSpec.few_missing p hn high hf two hard
  exfalso
  rcases h with eq|⟨one,exc⟩
  · have single : Forest.Single vs b := by refine ⟨g.nd,g.full,?_⟩;rw [len];grind
    exact SparseCore.excluded s len hn high par single hf two few sm
  apply RecSpec.no_extra del g high tr cov hb par full order path s (by grind)
  rw [RecSpec.exception,decide_eq_true_eq] at exc
  rcases exc with ⟨l,r,e⟩|⟨l,r,e⟩
  · exact .inl ⟨l,r,by rw [hf,e];rfl⟩
  · exact .inr ⟨l,r,by rw [hf,e];rfl⟩

theorem localized (hn : 9 ≤ n) : Localization n := by
  classical
  by_cases h : 33 ≤ n
  · exact localization33 h
  cases n with
  | zero => omega
  | succ N =>
    intro g len high
    exact remaining g len (by omega) (by omega) high

theorem all_orders (hn : 6 ≤ n) : Claims n := by
  by_cases sm : n ≤ 8
  · exact base_cases hn sm
  exact from_localization hn (localized (by omega))

#print axioms remaining
#print axioms localized
#print axioms all_orders
end Lollipop.Census
