/-
  Numeric form of the representative inequality. All sums, including
  the two resistance sums, are the canonical graph quantities. We also
  retain the unscaled total loss and the exact maximum-row witness.
-/
import AssemblyRows
namespace Lollipop.Assembly
open Network Local Graph Blocks
set_option maxHeartbeats 2500000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {i : V}
variable {A : V → V → Bool} {vs : List V}

def S (N j : Rat) := s6 (N+1) j / 6
def deduction (h t δ : Rat) := δ*(choose (h+1)+t*h)
def surplus (N h K D : Rat) := S N h - K - (N-h)*D
def hNat (b : Piece E) := b.ports.length - 1

theorem width_count (a : Atom b) : width b = (hNat b:Rat) := by
  have eq : b.ports.length = hNat b + 1 := by
    have := a.1
    unfold hNat
    omega
  rw [width,eq]
  grind

theorem rank_count [DecidableEq V] (a : Atom b) (pos : 0 < rank b) : IsCount (rank b) := by
  have count (es : List (Edge V)) : IsCount (total es (keeps b)) := by
    induction es with
    | nil => exact zero_count
    | cons e es ih =>
      rw [cons_total]
      apply add_count _ ih
      unfold keeps
      split
      · exact zero_count
      · exact one_count
  obtain ⟨m,eq⟩ := count E
  change edgeCount b = (m:Rat) at eq
  rw [rank,eq,width_count a] at pos ⊢
  have le : hNat b ≤ m := Rat.natCast_le_natCast.mp (by grind)
  have e : m-hNat b+hNat b=m := by omega
  have r := congrArg (fun x : Nat => (x:Rat)) e
  exact ⟨m-hNat b,by grind⟩

theorem sixS (N j : Rat) : 6*S N j = j*(j+1)*(j+2+3*(N-j)) := by
  unfold S s6
  grind

theorem T_cap (N j : Nat) (hj : j ≤ N) : Budget.T N j ≤ N*S N j := by
  induction j with
  | zero => simp [Budget.T,S,s6] <;> grind
  | succ j ih =>
    have prev := ih (by omega)
    have hj' := Rat.natCast_le_natCast.mpr hj
    have gj := Rat.natCast_nonneg (a:=j)
    let x := (j:Rat)+1
    let y := (N:Rat)+1-x
    have eq : x+y = (N:Rat)+1 := by unfold y; grind
    have lo : 0 ≤ x := by unfold x; grind
    have hi : 0 ≤ y := by unfold y x; grind
    have m : 2*min x y-1 ≤ N := by rw [Rat.min_def]; split <;> grind
    have bound := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right m lo) hi
    have step : S N ((j:Rat)+1) = S N j + x*y := by unfold S s6 y x; grind
    rw [Budget.T,Rat.natCast_add]
    change Budget.T N j + (2*min x y-1)*x*y ≤ (N:Rat)*S N ((j:Rat)+1)
    rw [step]
    grind

theorem P_exact (N j : Nat) (q : Rat) : Budget.P N q j = q*S N j-Budget.T N j := by
  rw [Budget.P,Budget.lift_cast,S]
  grind

structure Numeric (N j : Nat) (m K D δ ell HT : Rat) : Prop where
  half : S N j ≤ 2*surplus N j K D
  positive : 0 < surplus N j K D
  weak : Budget.T N j - deduction j ((N:Rat)-j) δ ≤ 2*N*surplus N j K D
  bound : ell*HT ≤ Blocks.bound N (S N N) (Budget.T N N) (surplus N j K D)
    (Budget.T N j - deduction j ((N:Rat)-j) δ) ell (m-N)
  increment : let B := surplus N j K D
              let u := m-N-ell
              let y := Budget.T N j - deduction j ((N:Rat)-j) δ
              ell*HT ≤ Blocks.bound N (S N N) (Budget.T N N) B y ell ell +
                2*u*ell*(S N N-2*B) - 2*B*u^2
  quadratic : let B := surplus N j K D
              let y := Budget.T N j - deduction j ((N:Rat)-j) δ
              2*B*(ell*HT-Blocks.bound N (S N N) (Budget.T N N) B y ell ell) ≤
                ell^2*(max 0 (S N N-2*B))^2

theorem numeric_of_bound {N j : Nat} {m K D δ ell HT : Rat}
    (large : 2 ≤ (j:Rat)) (fit : (j:Rat) ≤ N) (hd : 0 ≤ δ) (he : 0 < ell)
    (hl : ell ≤ m-N)
    (hk : 12*K ≤ (j:Rat)*(j+1:Rat)*(j+2:Rat)) (hr : 6*D ≤ (j:Rat)*(j+2:Rat))
    (rep : ell*HT ≤ ell*Budget.P N (2*m) N -
      (m-N)*(Budget.P N (2*m) j-base (2*m) j ((N:Rat)-j) K D δ)) :
    Numeric N j m K D δ ell HT := by
  let t := (N:Rat)-j
  let B := surplus N j K D
  let y := Budget.T N j - deduction j t δ
  let u := m-N-ell
  have nt : 0 ≤ t := by unfold t; grind
  have half : S N j ≤ 2*B := Reduction.half_budget large nt hk hr (sixS N j)
  have pos : 0 < B := by
    have h := Rat.mul_pos (Rat.mul_pos (show 0 < (j:Rat) by grind)
      (show 0 < (j:Rat)+1 by grind)) (show 0 < (j:Rat)+2+3*((N:Rat)-j) by grind)
    rw [← sixS] at h
    grind
  have dpos : 0 ≤ deduction j t δ := by
    have nn : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    have r := Rat.mul_nonneg nt nn
    have c := Rat.mul_nonneg (show 0 ≤ (j:Rat)+1 by grind) nn
    apply Rat.mul_nonneg hd
    unfold choose
    grind
  have weak : y ≤ 2*(N:Rat)*B :=
    Reduction.weak_loss Rat.natCast_nonneg half (T_cap N j (Rat.natCast_le_natCast.mp fit)) dpos
  have upper : ell*HT ≤ bound N (S N N) (Budget.T N N) B y ell (m-N) := by
    rw [P_exact,P_exact] at rep
    unfold bound B y t surplus deduction
    unfold base at rep
    grind
  have nu : 0 ≤ u := by unfold u; grind
  have inc := increment N (S N N) (Budget.T N N) B y ell u nu weak
  have quad := quadratic N (S N N) (Budget.T N N) B y ell u _ nu he pos weak Rat.le_refl
  have eq : ell+u = m-N := by unfold u; grind
  rw [eq] at inc quad
  refine ⟨half,pos,weak,upper,Rat.le_trans upper inc,?_⟩
  have mul := Rat.mul_le_mul_of_nonneg_left upper (show 0 ≤ 2*B by grind)
  change 2*B*(ell*HT-bound N (S N N) (Budget.T N N) B y ell ell) ≤
    ell^2*(max 0 (S N N-2*B))^2
  grind


variable [DecidableEq V]

noncomputable def Ksum (con : Connected E) (b : Piece E) :=
  Local.pairs (resistance con) b.ports

noncomputable def Dsum (con : Connected E) (b : Piece E) (i : V) :=
  total b.ports (resistance con i)

/-- The graph-specific data retained by the numerical reduction. -/
structure Selected (g : Census.Valid A vs) (N : Nat) (b : Piece (edges A vs)) (i : V) : Prop where
  atom : Atom b
  biconnected : Biconnected b
  large : 2 ≤ width b
  fit : width b ≤ (N:Rat)
  positive : 0 < rank b
  integer : IsCount (rank b)
  cap : rank b ≤ choose (width b)
  total : rank b ≤ ((edges A vs).length:Rat)-N
  residual : ((edges A vs).length:Rat)-N-rank b ≤ choose ((N:Rat)-width b)
  root : i ∈ b.ports
  maximum : ∀ j ∈ b.ports, Dsum g.con b j ≤ Dsum g.con b i
  cycleK : 12*Ksum g.con b ≤ width b*(width b+1)*(width b+2)
  cycleD : 6*Dsum g.con b i ≤ width b*(width b+2)
  diameter : ∀ x ∈ b.ports, ∀ y ∈ b.ports, 3*resistance g.con x y ≤ width b
  caps : ∀ M, (∀ x ∈ b.ports, ∀ y ∈ b.ports, x ≠ y → resistance g.con x y ≤ M) →
    Ksum g.con b ≤ width b + (choose (width b)-rank b)*M ∧ Dsum g.con b i ≤ width b*M
  numeric : Numeric N (hNat b) (edges A vs).length (Ksum g.con b) (Dsum g.con b i)
    (delta b) (rank b) (Census.HT g)

/-- The block charges and representative bounds (5), (7)–(10).
    No external local budgets, real-valued optimizers, current equations
    or decomposition hypotheses. -/
theorem full_reduction {N : Nat} (g : Census.Valid A vs) (len : vs.length = N+1)
    (hn : 10 ≤ N) (dense : 3*(N:Rat) ≤ 2*((edges A vs).length:Rat)) :
    let q := 2*((edges A vs).length:Rat)
    ∃ bs : List (Piece (edges A vs)), ∃ a : Entry, Tree (Budget.law N q hn dense) vs bs a ∧
      Covers bs ∧ a.size = (N:Rat) ∧ rankSum a.log = ((edges A vs).length:Rat)-N ∧
      Census.HT g + debt a.log ≤ Budget.P N q N ∧
      ∃ b ∈ bs, ∃ i, Selected g N b i := by
  obtain ⟨bs,a,t,c,s,r,loss,b,hb,atom,bc,big,fit,pos,cap,lo,hi,i,mem,mx,rep⟩ :=
    reduce g len hn dense
  have k := kirchhoff_cycle g.con atom big
  have d := row_cycle g.con atom big mem
  refine ⟨bs,a,t,c,s,r,loss,b,hb,i,atom,bc,big,fit,pos,rank_count atom pos,cap,lo,hi,
    mem,mx,k,d,fun _ hx _ hy => diameter g.con atom big hx hy,?_,?_⟩
  · intro M bound
    exact ⟨kirchhoff_cap g.con (simple_edges g) b _ mem M bound,row_cap g.con b _ mem M (bound _ mem)⟩
  · have hd : 0 ≤ delta b := by rw [delta,Rat.max_def]; split <;> grind
    rw [width_count atom] at big fit k d rep
    exact numeric_of_bound big fit hd pos lo k d rep

#print axioms Lollipop.Assembly.full_reduction
end Lollipop.Assembly
