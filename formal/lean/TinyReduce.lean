import TinyWitness
import ResidualPenalty
import ShortPrecise
import MidPath
import ShorterClique
namespace Lollipop.Assembly
open Graph Network Local Blocks
set_option maxHeartbeats 2400000
variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V} {N : Nat}
    {bs : List (Piece (edges A vs))} {D : Law} {a : Entry}

private theorem cuts : (List.range 29).all (fun j =>
    decide ((Lollipop.Medium.cutoff (8+j):Rat) ≤ 6*(Short.target (8+j)).value)) = true := by
  decide +kernel

theorem cutoff_small (hn : 8≤N) (up : N≤36) :
    (Lollipop.Medium.cutoff N:Rat) ≤ 6*Rank.Near.threshold (N+1) := by
  have h := of_decide_eq_true (List.all_eq_true.mp cuts (N-8) (List.mem_range.mpr (by omega)))
  rw [show 8+(N-8)=N by omega] at h
  rw [Short.target_eq N (by omega)]
  exact h

theorem tiny_no_extra (g : Census.Valid A vs)
    (hn : 9≤N) (up : N≤36) (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=(N:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S N j-Budget.T N j)
    (s : Selected g N b i) (one : missing b≤1) :
    Tiny.test N (hNat b) (Budget.lift (missing b))=true ∧
      ((edges A vs).length:Rat)-N-rank b=0 := by
  obtain ⟨f,hf⟩ := missing_count s.atom s.positive s.cap
  have small : f ≤ 1 := Rat.natCast_le_natCast.mp (by grind)
  have wh := width_count s.atom
  have big := s.large
  have lim := s.fit
  have sm : 2 ≤ hNat b := Rat.natCast_le_natCast.mp (by grind)
  have fi : hNat b ≤ N := Rat.natCast_le_natCast.mp (by grind)
  have cap : 2*f < hNat b*(hNat b-1) := by
    have e := congrArg (fun j : Nat => (j:Rat)) (show hNat b-1+1=hNat b by omega)
    have d : ((hNat b-1:Nat):Rat)=(hNat b:Rat)-1 := by grind
    apply Rat.natCast_lt_natCast.mp
    have p := s.positive
    unfold missing choose at hf
    rw [Rat.natCast_mul,Rat.natCast_mul,d,← wh]
    grind
  have ch := Residual.cast_raw (Residual.covered hn up sm fi small cap)
  simp only [Rat.intCast_natCast] at ch
  rw [Lollipop.Medium.path_eq (Nat.le_refl _),Lollipop.Medium.path_eq fi,
    Lollipop.Medium.tax_eq (Nat.le_refl _),Lollipop.Medium.tax_eq fi,← wh,← hf] at ch
  obtain ⟨x,hx,y,hy,_,rc⟩ := s.radius
  have nn : 0 ≤ missing b := by rw [hf]; exact Rat.natCast_nonneg
  have dr : (width b+1-2*missing b)*resistance g.con x y ≤ 2 := by
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl
    · have e := complete_end g.con (simple_edges g) b hx hy (by grind)
      rw [hf]; grind
    have e := rc.dense
    rw [hf] at e ⊢
    grind
  have kp := Rat.mul_le_mul_of_nonneg_left rc.Kcap (show 0 ≤ width b+1-2*missing b by grind)
  have dp := Rat.mul_le_mul_of_nonneg_left rc.Dcap (show 0 ≤ width b+1-2*missing b by grind)
  have := Rat.mul_le_mul_of_nonneg_left dr nn
  have := Rat.mul_le_mul_of_nonneg_left dr (show 0≤width b by grind)
  have er : width b*(width b-1)-2*missing b=2*rank b := by unfold missing choose;grind
  have tot := s.total
  let m := ((edges A vs).length:Rat)
  let u := m-N-rank b
  have nu : 0 ≤ u := by unfold u m;grind
  have disc (lt : u<3) : u=0 ∨ u=1 ∨ u=2 := by
    obtain ⟨k,hk⟩ := s.integer
    have lower : N+k ≤ (edges A vs).length := Rat.natCast_le_natCast.mp (by grind)
    have upper : (edges A vs).length < N+k+3 := Rat.natCast_lt_natCast.mp (by unfold u m at lt; grind)
    have p : (edges A vs).length=N+k ∨ (edges A vs).length=N+k+1 ∨ (edges A vs).length=N+k+2 := by omega
    unfold u m
    rcases p with e|e|e <;> rw [e] <;> grind
  have bd := s.numeric.bound
  rw [← wh] at bd
  have rn := Rat.natCast_le_natCast.mpr hn
  have t := cutoff_small (by omega : 8 ≤ N) up
  rw [show Budget.lift (missing b) = f by rw [hf,Budget.lift_cast]]
  refine Residual.force_zero rn big lim nn one er s.positive
    (show m=(N:Rat)+rank b+u by unfold u;grind) nu disc
    (show (Lollipop.Medium.cutoff N:Rat) ≤ 6*Census.HT g by grind)
    (K:=Ksum g.con b) (D:=Dsum g.con b i) (by grind) (by grind) rfl rfl bd ?_ ch
  intro pu le dense rules
  apply residual_penalty g tr cov mem par full order path s hn dense _ le pu
  have conv (a b : Nat) (e : (a:Rat)=(b:Rat)) : a=b := Rat.natCast_inj.mp e
  rcases rules with r|⟨r,h,w⟩|⟨r,h⟩|⟨r,h,w⟩
  · exact .inl (Rat.natCast_le_natCast.mp r)
  · exact .inr (.inl ⟨conv N 9 r,h,w⟩)
  · exact .inr (.inr (.inl ⟨conv N 10 r,h⟩))
  exact .inr (.inr (.inr ⟨conv N 10 r,h,w⟩))

#print axioms tiny_no_extra
end Lollipop.Assembly
