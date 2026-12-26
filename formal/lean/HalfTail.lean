import SingleCore
import AssemblyRefined
/- A replacement for a substantial part of the finite range in §6.
   Keeping the path subtraction and the linear term in the total cycle
   rank excludes every h ≤ N/2 when N ≥ 286. -/
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2400000
namespace Half
variable {N h t A K D j L H B M R Z W Y : Rat}

theorem surplus_half (p : Exterior.Profile h A K D)
    (wide : 6 ≤ h) (fit : h ≤ t) (row : A ≤ h-2 → D ≤ h) :
    4*(h+t+2)*(h*(h-1)-2*A) ≤
    2*h*(h+1)*(h+2+3*t)-12*(K+t*D) := by
  have ch := p.chords
  have fo := p.foster
  have nn : 0 ≤ h := by grind
  have mm := p.missing
  have sl := Rat.mul_nonneg (show 0 ≤ t-h by grind)
    (show 0 ≤ h^2-4*h+A by have := Rat.mul_nonneg nn (show 0 ≤ h-4 by grind); grind)
  have st := Rat.mul_le_mul_of_nonneg_left ch (show 0 ≤ t-h by grind)
  by_cases small : A ≤ h-2
  · have := Rat.mul_le_mul_of_nonneg_left (row small) nn
    have := Rat.mul_nonneg (show 0 ≤ 13*h+13 by grind) mm
    grind
  · have := Rat.mul_le_mul_of_nonneg_left ch nn
    have := Rat.mul_nonneg (show 0 ≤ 7*h+13 by grind) (show 0 ≤ A-(h-2) by grind)
    have := Rat.mul_nonneg (show 0 ≤ h-6 by grind) (show 0 ≤ h+5 by grind)
    grind

theorem full_path (N : Nat) : (N:Rat)^4 ≤ 12*Budget.T N N := by
  let a := N/2
  let b := N-a
  have eq : a+b=N := by unfold b a;omega
  have e := Budget.symmetric a b
  rw [eq] at e
  have u := Budget.q_eq N a (by unfold a; omega)
  have v := Budget.q_eq N b (by unfold b a;omega)
  unfold Q6 at u v
  have h := Rat.natCast_nonneg (a:=a)
  have h₂ := Rat.pow_nonneg (n:=2) h
  have h₃ := Rat.pow_nonneg (n:=3) h
  have h₄ := Rat.pow_nonneg (n:=4) h
  have cases : b=a ∨ b=a+1 := by unfold a b;omega
  rw [← eq] at u v e ⊢
  rcases cases with f|f <;> rw [f] at u v e ⊢ <;> grind

theorem sharper (hn : 286 ≤ N) (hl : 0 < R) (hr : 0 ≤ L)
    (all : N^4 ≤ 12*W) (loss : 3*Y ≤ 4*N*B)
    (strong : 2*(N+2)*R ≤ 3*B)
    (witness : R*H ≤ R*(2*(N+L)*Z-W)-L*(2*(N+L)*B-Y)) :
    9*(N+2)*(12*H-24*N*Z+N^4) ≤ (9*Z-2*N*(N+2))^2 := by
  have := Rat.mul_le_mul_of_nonneg_left loss hr
  have := Rat.mul_le_mul_of_nonneg_left strong
    (Rat.mul_nonneg hr (show 0 ≤ N+3*L by grind))
  have := Rat.mul_le_mul_of_nonneg_left all (Rat.le_of_lt hl)
  have cap : 3*(12*H-24*N*Z+N^4) ≤ 8*L*(9*Z-2*N*(N+2))-48*(N+2)*L^2 := by
    apply Rat.le_of_mul_le_mul_left _ hl
    grind
  have := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ N+2 by grind)
  have := Exterior.square (12*(N+2)*L-(9*Z-2*N*(N+2)))
  grind

theorem below (hn : 286 ≤ N)
    (cap : 9*(N+2)*(12*H-24*N*S N N+N^4) ≤ (9*S N N-2*N*(N+2))^2) :
    6250*H < Exterior.F (N+1) := by
  let z := N-286
  have hz : 0 ≤ z := by unfold z; grind
  have z2 := Rat.pow_nonneg (n:=2) hz
  have z3 := Rat.pow_nonneg (n:=3) hz
  have z4 := Rat.pow_nonneg (n:=4) hz
  have z5 := Rat.pow_nonneg (n:=5) hz
  have z6 := Rat.pow_nonneg (n:=6) hz
  have eq : N=z+286 := by unfold z; grind
  rw [eq] at cap ⊢
  apply Rat.lt_of_mul_lt_mul_left _ (show 0 ≤ z+286+2 by grind)
  unfold Exterior.F S s6 at *
  grind
end Half
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V} {g : Census.Valid A vs}
  {b : Piece (edges A vs)} {i : V} {N : Nat}

theorem Selected.middle_surplus (s : Selected g N b i) (wide : 6 ≤ width b)
    (fit : 2*width b ≤ (N:Rat)) :
    2*((N:Rat)+2)*rank b ≤ 3*surplus N (width b) (Ksum g.con b) (Dsum g.con b i) := by
  have q := Half.surplus_half s.profile wide (show width b ≤ (N:Rat)-width b by grind) (by
    intro sm
    obtain ⟨x₁,_,x₂,_,_,r⟩ := s.radius
    have z := Rat.mul_le_mul_of_nonneg_right
      (show 2 ≤ width b-missing b by grind) r.positive
    have y := r.dense
    have p := r.Dcap
    have x := Rat.mul_le_mul_of_nonneg_left
      (show resistance g.con x₁ x₂ ≤ 1 by grind)
      (show 0 ≤ width b by grind)
    grind)
  unfold missing choose at q
  have := sixS N (width b)
  unfold surplus
  grind

theorem Selected.half_excluded (s : Selected g N b i) (hn : 286 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) : (N:Rat) < 2*width b := by
  have ht := above_target (by omega : 145 ≤ N+1) high
  rw [Rat.natCast_add] at ht
  have hr : 286 ≤ (N:Rat) := Rat.natCast_le_natCast.mpr hn
  have lo := s.tail_excluded (by omega) (by grind)
  apply Classical.byContradiction
  intro bad
  have l := s.middle_surplus (by grind) (by grind)
  have fit := s.fit
  rw [width_count s.atom] at l fit bad
  have h := T_linear N (hNat b) (Rat.natCast_le_natCast.mp fit)
  have y := s.numeric.half
  have sh : 0 ≤ S N (hNat b) := by
    have pp := Rat.natCast_nonneg (a:=hNat b)
    have := Rat.mul_nonneg (Rat.mul_nonneg pp (show 0 ≤ (hNat b:Rat)+1 by grind))
      (show 0 ≤ (hNat b:Rat)+2+3*((N:Rat)-hNat b) by grind)
    have := sixS N (hNat b)
    grind
  have q := Rat.mul_le_mul_of_nonneg_right (show 4*(hNat b:Rat)-1 ≤ 2*(N:Rat) by grind) sh
  have w := Rat.mul_le_mul_of_nonneg_left y (Rat.natCast_nonneg (a:=N))
  have dd : 0 ≤ deduction (hNat b) ((N:Rat)-hNat b) (delta b) := by
    have t : 0 ≤ delta b := by unfold delta; rw [Rat.max_def];split <;> grind
    apply Rat.mul_nonneg t
    have p := Rat.natCast_nonneg (a:=hNat b)
    have := Rat.mul_nonneg p (show 0 ≤ (hNat b:Rat)+1 by grind)
    have := Rat.mul_nonneg (show 0 ≤ (N:Rat)-hNat b by grind) p
    unfold choose
    grind
  have bound := s.numeric.bound
  unfold Blocks.bound at bound
  have pos := s.positive
  have total := s.total
  have u := Half.sharper (H:=Census.HT g) (Z:=S N N)
    (L:=((edges A vs).length:Rat)-N) (Y:=Budget.T N (hNat b) -
    deduction (hNat b) ((N:Rat)-hNat b) (delta b)) hr pos (by grind)
    (Half.full_path N) (by grind) l (by grind)
  have := Half.below hr u
  grind

#print axioms Selected.half_excluded
end Lollipop.Assembly
