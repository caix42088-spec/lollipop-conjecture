/-
  Exact diameter, chord estimate and the three ranges of (15) for
  the representative chosen from an arbitrary dense graph.
-/
import AssemblyReduction
import AssemblyMiddle
import Chord
import Exterior
import DenseEnd
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2400000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {x y i : V}
variable {A : V → V → Bool} {vs : List V} {N : Nat}

theorem attained_max (con : Connected E) (atom : Atom b) :
    ∃ x ∈ b.ports, ∃ y ∈ b.ports, ∀ u ∈ b.ports, ∀ v ∈ b.ports,
      resistance con u v ≤ resistance con x y := by
  let xs := b.ports.flatMap (fun u => b.ports.map (fun v => (u,v)))
  have mem (p : V × V) : p ∈ xs ↔ p.1 ∈ b.ports ∧ p.2 ∈ b.ports := by
    obtain ⟨u,v⟩ := p
    simp [xs]
  have h : b.ports ≠ [] := by intro w; have := atom.1; simp [w] at this
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨p,hp,le⟩ := min_on xs (fun p => -resistance con p.1 p.2)
    (z,z) ((mem _).mpr ⟨hz,hz⟩)
  obtain ⟨l,r⟩ := (mem p).mp hp
  refine ⟨p.1,l,p.2,r,?_⟩
  intro u hu v hv
  have := le (u,v) ((mem _).mpr ⟨hu,hv⟩)
  grind

theorem quarter (con : Connected E) (atom : Atom b) (large : 2 ≤ width b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) : 4*resistance con x y ≤ width b+1 := by
  obtain ⟨xs,h,mem⟩ := common_cycle atom large hx hy
  have cap := cycle_distance con h mem
  have len := Rat.natCast_le_natCast.mpr (h.2.1.length_le_of_subset h.2.2.1)
  rw [List.length_cons] at len
  unfold width
  grind

theorem choose_count (j : Nat) : IsCount (choose j) := by
  induction j with
  | zero => refine ⟨0,?_⟩; unfold choose; grind
  | succ j ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m+j,?_⟩
    unfold choose at *
    grind

theorem count_sub {x y : Rat} (a : IsCount x) (c : IsCount y) (h : y ≤ x) : IsCount (x-y) := by
  obtain ⟨m,rfl⟩ := a
  obtain ⟨n,rfl⟩ := c
  have le := Rat.natCast_le_natCast.mp h
  have := congrArg (fun i : Nat => (i:Rat)) (show m-n+n=m by omega)
  exact ⟨m-n,by grind⟩

variable [DecidableEq V]

def missing (b : Piece E) := choose (width b)-rank b

theorem missing_count (atom : Atom b) (pos : 0 < rank b) (cap : rank b ≤ choose (width b)) :
    IsCount (missing b) := by
  apply count_sub _ (rank_count atom pos) cap
  rw [width_count atom]
  exact choose_count _

theorem diameter15 (con : Connected E) (simple : Simple E) (atom : Atom b)
    (big : 144 ≤ width b) (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    (3 ≤ missing b → 4*width b*resistance con x y ≤ 3*missing b) ∧
    (missing b ≤ 2 → 10*width b*resistance con x y ≤ 21) := by
  have chord := Variation.chord con simple atom (by grind) hx hy
  have dense := dense_end con simple b hx hy
  have nn : 0 ≤ width b := by grind
  have d := Rat.mul_le_mul_of_nonneg_left dense nn
  unfold missing
  constructor
  · intro many
    by_cases small : choose (width b)-rank b ≤ width b-3
    · have q := Rat.mul_nonneg (show 0 ≤ (choose (width b)-rank b)-3 by grind)
        (show 0 ≤ width b-3-(choose (width b)-rank b) by grind)
      apply Rat.le_of_mul_le_mul_left _ (show 0 < width b-(choose (width b)-rank b) by grind)
      grind
    by_cases large : 6*width b ≤ choose (width b)-rank b
    · grind
    · exact middle_diameter con simple atom big (by grind) (by grind) hx hy
  · intro few
    apply Rat.le_of_mul_le_mul_left _ (show 0 < width b-(choose (width b)-rank b) by grind)
    grind

structure Radius (h A K D M : Rat) : Prop where
  positive : 0 ≤ M
  cycle : 4*M ≤ h+1
  third : 3*M ≤ h
  chord : 2*h*M ≤ 3*h+A
  dense : (h-A)*M ≤ 2
  many : 144 ≤ h → 3 ≤ A → 4*h*M ≤ 3*A
  few : 144 ≤ h → A ≤ 2 → 10*h*M ≤ 21
  Kcap : K ≤ h+A*M
  Dcap : D ≤ h*M

theorem Selected.radius {g : Census.Valid A vs} {b : Piece (edges A vs)}
    (s : Selected g N b i) :
    ∃ x ∈ b.ports, ∃ y ∈ b.ports,
      (∀ u ∈ b.ports, ∀ v ∈ b.ports, resistance g.con u v ≤ resistance g.con x y) ∧
      Radius (width b) (missing b) (Ksum g.con b) (Dsum g.con b i) (resistance g.con x y) := by
  obtain ⟨x,hx,y,hy,cap⟩ := attained_max g.con s.atom
  obtain ⟨kc,dc⟩ := s.caps _ (fun u hu v hv _ => cap u hu v hv)
  have simple := simple_edges g
  exact ⟨x,hx,y,hy,cap,resistance_nonneg g.con x y,quarter g.con s.atom s.large hx hy,
    s.diameter _ hx _ hy,Variation.chord g.con simple s.atom s.large hx hy,
    dense_end g.con simple b hx hy,
    fun big => (diameter15 g.con simple s.atom big hx hy).1,
    fun big => (diameter15 g.con simple s.atom big hx hy).2,kc,dc⟩

theorem Selected.profile {g : Census.Valid A vs} {b : Piece (edges A vs)}
    (s : Selected g N b i) :
    Exterior.Profile (width b) (missing b) (Ksum g.con b) (Dsum g.con b i) := by
  obtain ⟨x,_,y,_,_,r⟩ := s.radius
  have nn : 0 ≤ missing b := by have := s.cap; unfold missing; grind
  refine ⟨s.large,nn,s.cycleK,s.cycleD,?_,?_,?_⟩
  · have := Rat.mul_le_mul_of_nonneg_left r.cycle nn
    have := r.Kcap
    grind
  · have := r.Dcap
    have := r.chord
    grind
  · intro h a
    have t := r.dense
    have p := Rat.mul_le_mul_of_nonneg_right (show 2 ≤ width b-missing b by grind) r.positive
    have := Rat.mul_le_mul_of_nonneg_left (show resistance g.con x y ≤ 1 by grind)
      (show 0 ≤ width b by grind)
    have := r.Dcap
    grind

theorem Selected.long_tail {g : Census.Valid A vs} {b : Piece (edges A vs)}
    (s : Selected g N b i) (h : 3*width b ≤ N) :
    3*(N:Rat)*rank b ≤ 4*surplus N (width b) (Ksum g.con b) (Dsum g.con b i) := by
  have bound := Exterior.long_exterior s.profile (show 2*width b ≤ (N:Rat)-width b by grind)
  have eq := sixS N (width b)
  unfold Exterior.diff missing choose at bound
  unfold surplus
  grind

#print axioms Lollipop.Assembly.diameter15
#print axioms Lollipop.Assembly.Selected.radius
#print axioms Lollipop.Assembly.Selected.profile
#print axioms Lollipop.Assembly.Selected.long_tail
end Lollipop.Assembly
