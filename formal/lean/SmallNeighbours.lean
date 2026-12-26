import SmallCut
namespace Lollipop.Assembly.Short
open Network Local Graph
set_option maxHeartbeats 3200000

variable {V : Type} {A : V → V → Bool} {vs xs : List V} {N : Nat}
    {E : List (Edge V)} {x y : V}

theorem adjacent (con : Connected E) (e : (x,y) ∈ E ∨ (y,x) ∈ E) :
    resistance con x y ≤ 1 := by
  rcases e with h|h
  · exact resistance_edge con h
  · rw [resistance_symm]; exact resistance_edge con h

theorem neighbour (con : Connected E) (gr : Grown E xs) (nd : xs.Nodup)
    (len : 2 ≤ xs.length) (hy : y ∈ xs) :
    ∃ z ∈ xs, z ≠ y ∧ resistance con y z ≤ 1 := by
  induction gr with
  | start a => simp at len
  | @add vs a b gr hb e ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := adjacent con e
    rcases List.mem_cons.mp hy with eq|hy
    · subst y
      exact ⟨b,List.mem_cons_of_mem _ hb,fun f => fresh (f ▸ hb),h⟩
    by_cases sy : y=b
    · subst y
      exact ⟨a,List.mem_cons_self,fun f => fresh (f ▸ hb),by rw [resistance_symm]; exact h⟩
    have size : 2 ≤ vs.length := distinct_two hy hb sy
    obtain ⟨z,hz,ne,le⟩ := ih tail size hy
    exact ⟨z,List.mem_cons_of_mem _ hz,ne,le⟩

theorem discount (con : Connected E) (gr : Grown E xs) (nd : xs.Nodup)
    (hy : y ∈ xs) (e : (x,y) ∈ E ∨ (y,x) ∈ E) :
    (if xs.length = 1 then (16:Rat) else 25) ≤
      total xs (fun i => (resistance con x i - 5)^2) := by
  classical
  have h := adjacent con e
  have pos (i : V) : 0 ≤ (resistance con x i - 5)^2 := square _
  have h₁ := Rat.mul_nonneg (show 0 ≤ 1-resistance con x y by grind)
    (show 0 ≤ 9-resistance con x y by grind)
  split
  · have f := one_member xs pos hy
    grind
  next low =>
    have p := List.length_pos_of_mem hy
    obtain ⟨z,hz,ne,le⟩ := neighbour con gr nd (by omega) hy
    have bound := resistance_triangle con x y z
    have h₂ := Rat.mul_nonneg (show 0 ≤ 2-resistance con x z by grind)
      (show 0 ≤ 8-resistance con x z by grind)
    have sm : total xs (fun i => 16*mark y i + 9*mark z i) ≤
        total xs (fun i => (resistance con x i - 5)^2) := by
      apply sum_le_on
      intro i _
      have := pos i
      unfold mark
      split <;> split <;> grind
    rw [total_add xs (fun i => 16*mark y i) (fun i => 9*mark z i),
      total_scalar xs 16 (mark y), total_scalar xs 9 (mark z),
      mark_total xs nd y, mark_total xs nd z, ite_eq_left hy, ite_eq_left hz] at sm
    grind

theorem savings (con : Connected E) (gr : Grown E xs) (nd : xs.Nodup) :
    (if xs.length = 1 then 0 else 25*(xs.length:Rat)-34) ≤
      pairs (fun i j => (resistance con i j - 5)^2) xs := by
  induction gr with
  | start a => simp [pairs,total] <;> grind
  | @add vs x y gr hy e ih =>
    have h := discount con gr (List.nodup_cons.mp nd).2 hy e
    have p := ih (List.nodup_cons.mp nd).2
    have q := List.length_pos_of_mem hy
    rw [pairs,List.length_cons,ite_eq_right (by omega)]
    by_cases hv : vs.length=1
    · rw [ite_eq_left hv] at h p
      rw [hv]; grind
    · rw [ite_eq_right hv] at h p
      grind

theorem improved (g : Census.Valid A vs) (hn : 2 ≤ vs.length) :
    Census.HT g + (25*(vs.length:Rat)-34) ≤
      (2*((edges A vs).length:Rat)-10)*kirchhoff g + pairCount vs.length*25 := by
  obtain ⟨o,_⟩ := List.exists_mem_of_ne_nil vs (List.length_pos_iff.mp (by omega))
  obtain ⟨ys,e,gr⟩ := grow g.con _ g.nd g.full o
  have d := savings g.con gr (e.nodup_iff.mpr g.nd)
  rw [e.length_eq,ite_eq_right (by omega)] at d
  let k := 2*((edges A vs).length:Rat)-10
  have c : ∀ i j, Census.cost (Census.time g) i j + (resistance g.con i j-5)^2 ≤
      k*resistance g.con i j+25 := by
    intro i j
    have f := max_bound_canonical g.con (g.con.route i j)
    change max (hittingTime g.con i j) (hittingTime g.con j i) + _ ≤ _
    unfold k
    grind
  have h := pairs_mono ys c
  rw [pairs_add ys (Census.cost (Census.time g)) (fun i j => (resistance g.con i j-5)^2),
    pairs_add ys (fun i j => k*resistance g.con i j) (fun _ _ => 25),
    pairs_scalar ys k (resistance g.con), pairs_const, pairs_perm_resistance g.con e,
    Census.cost_perm e,e.length_eq] at h
  unfold Census.HT kirchhoff
  unfold k at h
  grind

theorem exceptional (g : Census.Valid A vs) (len : vs.length=N+1)
    (cases : (N=8 ∧ (edges A vs).length=8) ∨ (N=10 ∧ (edges A vs).length=11)) :
    Census.HT g < Rank.Near.threshold (N+1) := by
  have h := improved g (by omega)
  have z := wiener_bound g
  rw [len] at h z
  rw [target_eq N (by omega)]
  rcases cases with ⟨rfl,e⟩|⟨rfl,e⟩
  · have c : 1435 ≤ (target 8).value := by decide +kernel
    rw [e] at h
    unfold pairCount at h
    grind
  · have c : 3802 ≤ (target 10).value := by decide +kernel
    rw [e] at h
    unfold pairCount at h
    grind

variable [DecidableEq V]

theorem dense_eleven (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 10 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    3*(N:Rat) ≤ 2*((edges A vs).length:Rat) := by
  rcases few_contender g len hn high with h|h
  · exact h
  · have := exceptional g len (.inr h)
    grind

omit [DecidableEq V] in
theorem nine_bound (g : Census.Valid A vs) (len : vs.length=9)
    (high : Rank.Near.threshold 9 ≤ Census.HT g) :
    9 ≤ (edges A vs).length := by
  have h := wiener_cut (N:=8) g len (by omega) (by omega) high
  change 7 < (edges A vs).length at h
  by_cases e : (edges A vs).length=8
  · have f := exceptional (N:=8) g len (.inl ⟨rfl,e⟩)
    change Census.HT g < Rank.Near.threshold 9 at f
    grind
  omega

#print axioms dense_eleven
#print axioms nine_bound


end Lollipop.Assembly.Short

