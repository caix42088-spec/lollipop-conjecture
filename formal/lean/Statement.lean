import Classify
import Optimizer
namespace Lollipop.Census
open Graph
set_option maxHeartbeats 2000000
variable {V : Type} {A : V → V → Bool} {xs ys : List V} {n p : Nat}

/-- Complete labelled matrices are compared on a permuted enumeration.
    Such a labelling realizes an adjacency-preserving bijection. -/
theorem relabel {W : Type} [Inhabited W] {B : W → W → Bool} {zs : List W}
    (nd : ys.Nodup) (all : ∀ i, i ∈ ys) (nd' : zs.Nodup) (all' : ∀ j, j ∈ zs)
    (eq : tab A ys = tab B zs) :
    ∃ σ : V → W, Function.Injective σ ∧ (∀ j, ∃ i, σ i = j) ∧
      ∀ i j, A i j = B (σ i) (σ j) := by
  have len : zs.length = ys.length := by
    have h := congrArg List.length eq
    simp [tab] at h
    exact h.symm
  obtain ⟨σ,rfl⟩ := realize nd len
  have inj : Function.Injective σ := by
    intro i j e
    obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp (all i)
    obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp (all j)
    have ra : a < (ys.map σ).length := by simpa
    have rb : b < (ys.map σ).length := by simpa
    have eqv : (ys.map σ)[a] = (ys.map σ)[b] := by simpa using e
    have he : a = b := nd'.getElem_inj.mp eqv
    subst b; rfl
  refine ⟨σ,inj,fun j => ?_,fun i j => ?_⟩
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp (all' j)
    exact ⟨i,hi⟩
  · unfold tab at eq
    rw [List.map_map] at eq
    have r := List.map_inj_left.mp eq i (all i)
    simp only [Function.comp_def,List.map_map] at r
    exact List.map_inj_left.mp r j (all j)

theorem deleted_separate (hn : p ≤ n) (hp : 4 ≤ p) (g : Valid A xs)
    (hm : IsModel A xs n p true) : ¬ IsL A xs n := by
  rintro ⟨q,_,_,zs,hz,eq⟩
  obtain ⟨ys,hy,he⟩ := hm
  have : Inhabited (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨σ,is,os,cs⟩ := relabel (hy.nodup_iff.mpr g.nd) (fun i => hy.mem_iff.mpr (g.full i))
    (List.nodup_finRange n) (fun j => List.mem_finRange j) he
  obtain ⟨τ,it,_,ct⟩ := relabel (hz.nodup_iff.mpr g.nd) (fun i => hz.mem_iff.mpr (g.full i))
    (List.nodup_finRange n) (fun j => List.mem_finRange j) eq
  let f := fun i => Classical.choose (os i)
  have right (i : Fin n) : σ (f i) = i := Classical.choose_spec (os i)
  refine deleted_not_lollipop hp hn q (fun i => τ (f i)) ?_ ?_
  · intro i j e
    exact (right i).symm.trans ((congrArg σ (it e)).trans (right j))
  · intro i j
    have h := (cs (f i) (f j)).symm.trans (ct (f i) (f j))
    rwa [right,right] at h

/-- Invariance of the graph score, using first-step uniqueness rather
    than any precomputed values. -/
theorem same_score {W : Type} [Inhabited W] {B : W → W → Bool} {zs : List W}
    (g : Valid A xs) (k : Valid B zs) (e : ys.Perm xs) (eq : tab A ys = tab B zs) :
    HT g = HT k := by
  have full (i : V) := e.mem_iff.mpr (g.full i)
  have nd := e.nodup_iff.mpr g.nd
  have len : zs.length = ys.length := by
    have h := congrArg List.length eq
    simp [tab] at h
    exact h.symm
  obtain ⟨σ,hσ⟩ := realize nd len
  have inj : Function.Injective σ := by
    intro i j f
    obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp (full i)
    obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp (full j)
    have ra : a < (ys.map σ).length := by simpa
    have rb : b < (ys.map σ).length := by simpa
    have eqv : (ys.map σ)[a] = (ys.map σ)[b] := by simpa using f
    have he := (show (ys.map σ).Nodup from hσ.symm ▸ k.nd).getElem_inj.mp eqv
    subst b; rfl
  have c (i j : V) : A i j = B (σ i) (σ j) := by
    rw [← hσ] at eq
    unfold tab at eq
    rw [List.map_map] at eq
    have r := List.map_inj_left.mp eq i (full i)
    simp only [Function.comp_def,List.map_map] at r
    exact List.map_inj_left.mp r j (full j)
  have ht (i j : V) : time g i j = time k (σ i) (σ j) := by
    refine exact_time g e j (fun a => time k (σ a) (σ j)) ?_ i
    have st := time_step k (σ j)
    refine ⟨st.1,fun a ne => ?_⟩
    have step := st.2 (σ a) (fun he => ne (inj he))
    unfold Local.total at step ⊢
    have sub (u : W → Rat) : zs.map u = ys.map (fun i => u (σ i)) := by rw [←hσ,List.map_map];rfl
    rw [sub,sub] at step
    simpa only [Function.comp_def,c] using step
  have sum (l : List V) : Local.pairs (cost (time g)) l =
      Local.pairs (cost (time k)) (l.map σ) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,Local.pairs,Local.pairs,ih]
      have row : cost (time g) i = fun j => cost (time k) (σ i) (σ j) := by
        funext j; unfold cost; rw [ht,ht]
      simp only [row,Local.total,List.map_map,Function.comp_def]
  unfold HT
  exact (cost_perm e _).symm.trans ((sum ys).trans (congrArg _ hσ))

theorem score_model {b : Bool} (ok : b = true → 4 ≤ p) (pos : 0 < n)
    (g : Valid A xs) (h : IsModel A xs n p b) :
    HT g = HT (modelGraph n p b ok) := by
  letI : Inhabited (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨ys,e,he⟩ := h
  exact same_score g _ e he

/-- Specification for the three extremal claims. The witnesses are actual
    graphs with HT computed from their first-step solutions. -/
structure Podium (n w s d : Nat) (b : Bool) (gold silver bronze : Rat) : Prop where
  legal : 2 ≤ w ∧ w ≤ n ∧ 2 ≤ s ∧ s ≤ n ∧ (b = true → 4 ≤ s ∧ s < n) ∧ 4 ≤ d ∧ d < n
  champion : ∀ (ok : false = true → 4 ≤ w), HT (modelGraph n w false ok) = gold
  runner : ∀ (ok : b = true → 4 ≤ s), HT (modelGraph n s b ok) = silver
  outside : ∀ (ok : true = true → 4 ≤ d), HT (modelGraph n d true ok) = bronze
  gap : silver < gold
  comparison : ∀ {V : Type} {A : V → V → Bool} {xs : List V} (g : Valid A xs),
    xs.length = n →
    (IsModel A xs n w false ∧ HT g = gold ∨
     IsModel A xs n s b ∧ HT g = silver ∨ HT g < silver) ∧
    (¬ IsL A xs n → (IsModel A xs n d true ∧ HT g = bronze) ∨ HT g < bronze)

theorem podium_outside {w s d : Nat} {b : Bool} {u v r : Rat}
    (a : Podium n w s d b u v r) :
    ¬ IsL (model n d true) (List.finRange n) n := by
  have hd : 4 ≤ d ∧ d < n := a.legal.2.2.2.2.2
  exact deleted_separate (by omega : d ≤ n) hd.1 (modelGraph n d true (fun _ => hd.1))
    ⟨_,.refl _,rfl⟩
#print axioms same_score
#print axioms podium_outside
end Lollipop.Census
