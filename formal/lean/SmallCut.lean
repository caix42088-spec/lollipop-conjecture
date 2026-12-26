import SmallBudget
import DenseEnd
namespace Lollipop.Assembly.Short
open Network Local Graph Blocks Budget
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def rad (h l : Rat) :=
  let A := choose h - l
  if A < h then min (h/3) (2/(h-A)) else h/3

def capK (h l : Rat) := min (h*(h+1)*(h+2)/12) (h+(choose h-l)*rad h l)
def capD (h l : Rat) := min (h*(h+2)/6) (h*rad h l)

def upper (N h : Nat) (m l : Rat) :=
  let x := (h:Rat)
  let B := surplus N h (capK x l) (capD x l)
  let δ := max 2 (x-(choose x-l))
  let y := T N h - deduction x ((N:Rat)-x) δ
  Blocks.bound N (S N N) (T N N) B y l (m-N)

def test (N m h l : Nat) : Bool :=
  if h < 2 ∨ l = 0 ∨ h*(h-1) < 2*l ∨ (N-h)*(N-h-1) < 2*(m-N-l) then true
  else decide (upper N h m l < (l:Rat)*(target N).value)

def testAll (N : Nat) :=
  (List.range ((3*N+1)/2 - bottom N)).all fun i =>
    let m := bottom N+i
    (List.range (N+1)).all fun h =>
      (List.range (m-N+1)).all fun l => test N m h l


variable {V : Type} {vs : List V} {A : V → V → Bool} [DecidableEq V]
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V} {N m h l : Nat}

theorem upper_valid (s : Selected g N b i) :
    rank b * Census.HT g ≤ upper N (hNat b) (edges A vs).length (rank b) := by
  have bound : ∀ x ∈ b.ports, ∀ y ∈ b.ports, x ≠ y →
      resistance g.con x y ≤ rad (width b) (rank b) := by
    intro x hx y hy _
    have e := s.diameter x hx y hy
    have k := dense_end g.con (simple_edges g) b hx hy
    dsimp only [rad]
    split
    · have p : 0 < width b-(choose (width b)-rank b) := by grind
      have t : resistance g.con x y ≤ 2/(width b-(choose (width b)-rank b)) := by
        apply Rat.le_of_mul_le_mul_right _ p
        rw [Rat.div_mul_cancel (by grind)]
        grind
      rw [Rat.min_def]; split <;> grind
    · grind
  obtain ⟨k,d⟩ := s.caps _ bound
  have ck := s.cycleK
  have cd := s.cycleD
  have x : Ksum g.con b ≤ capK (width b) (rank b) := by unfold capK; rw [Rat.min_def]; split <;> grind
  have y : Dsum g.con b i ≤ capD (width b) (rank b) := by unfold capD; rw [Rat.min_def]; split <;> grind
  have fit := s.fit
  have p := s.positive
  have tot := s.total
  have nn := Rat.natCast_nonneg (a:=N)
  have z := s.numeric.bound
  unfold delta at z
  rw [width_count s.atom] at x y fit z
  have t := Rat.mul_le_mul_of_nonneg_left y (show 0 ≤ (N:Rat)-hNat b by grind)
  have r := Rat.mul_le_mul_of_nonneg_left
    (show Ksum g.con b+((N:Rat)-hNat b)*Dsum g.con b i ≤
     capK (hNat b) (rank b)+((N:Rat)-hNat b)*capD (hNat b) (rank b) by grind)
    (Rat.mul_nonneg (show 0 ≤ ((edges A vs).length:Rat)-N by grind)
      (show 0 ≤ 2*((edges A vs).length:Rat) by grind))
  dsimp only [upper,Blocks.bound,surplus] at z ⊢
  grind

theorem checked : (List.range 7).all (fun i => testAll (10+i)) = true := by decide +kernel

theorem selected_excludes (s : Selected g N b i) (hn : 10 ≤ N) (hs : N ≤ 16)
    (hm : bottom N ≤ (edges A vs).length) (few : 2*(edges A vs).length < 3*N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) : False := by
  obtain ⟨l,he⟩ := s.integer
  have z := upper_valid s
  have low := s.large
  have fit := s.fit
  have pos := s.positive
  have cap := s.cap
  have tot := s.total
  have res := s.residual
  unfold choose at cap res
  rw [width_count s.atom] at low fit cap res
  rw [he] at pos cap tot res z
  have a : N+2 ≤ (edges A vs).length := by unfold bottom at hm; split at hm <;> omega
  have c : 2 ≤ hNat b := Rat.natCast_le_natCast.mp (by grind)
  have d : hNat b ≤ N := Rat.natCast_le_natCast.mp fit
  have e : 0 < l := Rat.natCast_pos.mp pos
  have f : l+N ≤ (edges A vs).length := Rat.natCast_le_natCast.mp (by grind)
  have v := List.all_eq_true.mp checked (N-10) (List.mem_range.mpr (by omega))
  rw [show 10+(N-10)=N by omega] at v
  have w := List.all_eq_true.mp v ((edges A vs).length - bottom N) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hm] at w
  have x := List.all_eq_true.mp w (hNat b) (List.mem_range.mpr (by omega))
  have y := List.all_eq_true.mp x l (List.mem_range.mpr (by omega))
  have ca : 2*l ≤ hNat b*(hNat b-1) := by
    have eq : ((hNat b-1:Nat):Rat) = (hNat b:Rat)-1 := by
      have := congrArg (fun j : Nat => (j:Rat)) (show hNat b-1+1=hNat b by omega)
      grind
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_mul,eq]
    grind
  have re : 2*((edges A vs).length-N-l) ≤ (N-hNat b)*(N-hNat b-1) := by
    by_cases heq : hNat b=N
    · rw [heq] at res
      have cmp : (edges A vs).length ≤ N+l := Rat.natCast_le_natCast.mp (by grind)
      omega
    have t := congrArg (fun j : Nat => (j:Rat)) (show N-hNat b+hNat b=N by omega)
    have u := congrArg (fun j : Nat => (j:Rat)) (show N-hNat b-1+1=N-hNat b by omega)
    have r := congrArg (fun j : Nat => (j:Rat)) (show (edges A vs).length-N-l+N+l=(edges A vs).length by omega)
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_mul,show ((N-hNat b:Nat):Rat)=(N:Rat)-hNat b by grind,
      show ((N-hNat b-1:Nat):Rat)=(N:Rat)-hNat b-1 by grind]
    grind
  unfold test at y
  rw [ite_eq_right (by omega)] at y
  have q := of_decide_eq_true y
  rw [target_eq N (by omega)] at high
  have := Rat.mul_le_mul_of_nonneg_left high (Rat.le_of_lt pos)
  grind

theorem few_contender (g : Census.Valid A vs) (len : vs.length=N+1)
    (hn : 10 ≤ N) (high : Rank.Near.threshold (N+1) ≤ Census.HT g) :
    3*(N:Rat) ≤ 2*((edges A vs).length:Rat) ∨ (N=10 ∧ (edges A vs).length=11) := by
  by_cases lg : 17 ≤ N
  · exact .inl (dense_eighteen g len lg high)
  have hh := wiener_cut g len (by omega) (by omega) high
  by_cases bot : bottom N ≤ (edges A vs).length
  · by_cases few : 2*(edges A vs).length < 3*N
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := shortReduction g len (by omega) (by omega) bot
      exact False.elim (selected_excludes s hn (by omega) bot few high)
    · have f := Rat.natCast_le_natCast.mpr (Nat.le_of_not_gt few)
      exact .inl (by grind)
  right
  unfold bottom at bot
  rw [ite_eq_right (by omega)] at bot
  have f : N=10 ∨ N+2 ≤ cutoff N+1 := by unfold cutoff; split <;> omega
  have x : N=10 := by omega
  subst N
  change 10 < (edges A vs).length at hh
  change ¬ 12 ≤ (edges A vs).length at bot
  omega

#print axioms few_contender


end Lollipop.Assembly.Short

