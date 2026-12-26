import RootCases8
import RootCases9
import RootCases10
import RootCases11
import RootCases12
import RootCases13
import RecForest
import RootSound
namespace Lollipop.SparseCore
open Census Assembly Network Graph Local Assembly.Forest
set_option maxHeartbeats 2500000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs ys : List V}
    {b : Piece (edges A vs)} {r : V} {t z d : Nat}

theorem everything {N h a : Nat} (hn : 8 ≤ N) (few : a ≤ 5) (sm : RecSpec.small N h a = true) :
    Verified N h a := by
  have up : N-8 < RecSpec.smallCases.length := by
    by_cases e : N-8 < RecSpec.smallCases.length
    · exact e
    rw [RecSpec.small,List.getElem?_eq_none (by omega)] at sm
    contradiction
  change N-8<10 at up
  have cases : N=8 ∨ N=9 ∨ N=10 ∨ N=11 ∨ N=12 ∨ N=13 ∨ N=14 ∨ N=15 ∨ N=16 ∨ N=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have k : (h,a) ∈ ([(4,2),(4,3),(5,2),(5,3),(5,4),(5,5),(6,7),(6,8)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core_8_4_2
    · exact core_8_4_3
    · exact core_8_5_2
    · exact core_8_5_3
    · exact core_8_5_4
    · exact core_8_5_5
    · omega
    · omega
  · have k : (h,a) ∈ ([(5,2),(5,3),(5,4),(6,4),(6,7),(6,8)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core_9_5_2
    · exact core_9_5_3
    · exact core_9_5_4
    · exact core_9_6_4
    · omega
    · omega
  · have k : (h,a) ∈ ([(5,2),(5,3),(6,2),(6,3),(6,4),(6,5),(6,7),(7,9),(7,10)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core_10_5_2
    · exact core_10_5_3
    · exact core_10_6_2
    · exact core_10_6_3
    · exact core_10_6_4
    · exact core_10_6_5
    · omega
    · omega
    · omega
  · have k : (h,a) ∈ ([(6,2),(6,3),(6,4),(7,5),(7,9)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core_11_6_2
    · exact core_11_6_3
    · exact core_11_6_4
    · exact core_11_7_5
    · omega
  · have k : (h,a) ∈ ([(7,2),(7,5),(7,9),(8,11)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core_12_7_2
    · exact core_12_7_5
    · omega
    · omega
  · have k : (h,a) ∈ ([(7,2)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩
    · exact core_13_7_2
  · contradiction
  · contradiction
  · have k : (h,a) ∈ ([(11,23)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩
    · omega
  · have k : (h,a) ∈ ([(11,23)] : List (Nat×Nat)) :=
      List.contains_iff_mem.mp sm
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩
    · omega

theorem excluded {g : Valid A vs} {N f : Nat} {i : V} {D : Blocks.Law}
    (s : Selected g N b i) (len : vs.length=N+1) (hn : 8 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ HT g)
    (par : Parameters (edges A vs) vs D) (single : Single vs b)
    (hf : missing b=(f:Rat)) (two : 2 ≤ f) (few : f ≤ 5) (sm : RecSpec.small N (hNat b) f=true) :
    False := by
  obtain ⟨r,hr,le⟩ := RecSpec.compress s len hn high par single hf two few sm
  have sz : b.ports.length=hNat b+1 := by have := s.atom.1;unfold hNat;omega
  have wh := width_count s.atom
  have m : ((edges A vs).length:Rat) = (N:Rat)+Assembly.choose (hNat b)-f := by
    have h := single.rank_eq
    rw [len] at h
    rw [← wh,← hf]
    unfold missing;grind
  have ext : outside vs b = ((N-hNat b:Nat):Rat) := by
    have fit : hNat b ≤ N := Rat.natCast_le_natCast.mp (by have := s.fit;grind)
    have q := congrArg (fun j : Nat => (j:Rat)) (show N-hNat b+hNat b=N by omega)
    rw [outside_eq b len,wh]
    grind
  rw [m,Short.target_eq _ (by omega)] at le
  exact (Rat.not_le.mpr (sound g s.atom s.large hr sz ext hf two few (everything hn few sm))) le

#print axioms everything
#print axioms excluded
end Lollipop.SparseCore
