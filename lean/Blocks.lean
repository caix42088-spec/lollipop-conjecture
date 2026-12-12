/-
  Abstract block-tree estimate (4), (5), (8), (9), over exact rationals.
  The interpretation of a graph as a decorated tree is in the paper.
  No already-telescoped upper bound is required from a component.
-/
import Init
namespace Lollipop.Blocks

set_option maxHeartbeats 2500000

/-- A branch size must be a count. No value of the budget P at a
    noninteger argument ever enters the induction. -/
def IsCount (r : Rat) : Prop := ∃ k : Nat, r=(k:Rat)

theorem zero_count : IsCount 0 := ⟨0,by grind⟩
theorem one_count : IsCount 1 := ⟨1,by grind⟩
theorem add_count {x y : Rat} (hx : IsCount x) (hy : IsCount y) : IsCount (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by grind⟩

/-- N=n-1, q=2m. The only assumption on the budget is (4). -/
structure Law where
  N : Rat
  q : Rat
  P : Rat → Rat
  order : 0 ≤ N
  edges : 0 ≤ q
  empty : P 0 = 0
  merge : ∀ a b : Rat, IsCount a → IsCount b → 0 ≤ a → 0 ≤ b → a+b ≤ N →
    q*a*b*(N-a-b) ≤ 3*(P (a+b)-P a-P b)

structure Charge where
  rank : Rat
  gap : Rat
  positive : 0 < rank

def debt : List Charge → Rat
  | [] => 0
  | c::cs => c.gap + debt cs

def rankSum : List Charge → Rat
  | [] => 0
  | c::cs => c.rank + rankSum cs

structure Entry where
  size : Rat
  cost : Rat
  log : List Charge

def zero : Entry := ⟨0,0,[]⟩
def join (a b : Entry) : Entry := ⟨a.size+b.size, a.cost+b.cost, a.log++b.log⟩
def extend (a : Entry) (c : Rat) : Entry := ⟨a.size+1,a.cost+c,a.log⟩
def pack : List Entry → Entry
  | [] => zero
  | a::as => join a (pack as)
def pairs : List Entry → Rat
  | [] => 0
  | a::as => a.size*(pack as).size+pairs as

def nonbridge (D : Law) (as : List Entry) (h M E l : Rat) (hl : 0 < l) : Entry :=
  let a := pack as
  ⟨h+a.size,
   a.cost+E+D.q*M*((D.N-h-a.size)*a.size+pairs as),
   ⟨l,D.P h-E,hl⟩::a.log⟩

/-- Each constructor uses only the graph-specific local inequalities.
    'fork' merges children at an original vertex.
    'bridge' uses the cut bound for a bridge.
    'block' uses (5) for one nonbridge block, with its outside weights.
    An upper estimate can be used as the local cost. -/
inductive Built (D : Law) : Entry → Prop where
  | leaf : Built D zero
  | fork {a b : Entry} (ha : Built D a) (hb : Built D b)
      (hsize : a.size+b.size ≤ D.N) : Built D (join a b)
  | bridge {a : Entry} {c : Rat} (ha : Built D a)
      (hsize : a.size+1 ≤ D.N) (he : c ≤ D.P (a.size+1)-D.P a.size) :
      Built D (extend a c)
  | block {as : List Entry} {h M E l : Rat}
      (children : ∀ a ∈ as, Built D a)
      (hi : IsCount h) (hl : 0 < l) (hm : 0 ≤ M) (hdiam : 3*M ≤ h)
      (hsize : h+(pack as).size ≤ D.N) :
      Built D (nonbridge D as h M E l hl)

theorem append_debt (a b : List Charge) : debt (a++b)=debt a+debt b := by
  induction a with
  | nil => simp [debt] <;> grind
  | cons c a ih => rw [List.cons_append, debt, debt, ih]; grind

def Good (D : Law) (a : Entry) : Prop :=
  IsCount a.size ∧ 0 ≤ a.size ∧ a.size ≤ D.N ∧ a.cost + debt a.log ≤ D.P a.size

variable {D : Law}

theorem pack_positive (as : List Entry) (ok : ∀ a ∈ as, Good D a) :
    0 ≤ (pack as).size ∧ 0 ≤ pairs as := by
  induction as with
  | nil => simp [pack,zero,pairs] <;> grind
  | cons a as ih =>
    have ha := (ok a List.mem_cons_self).2.1
    obtain ⟨hv,hx⟩ := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    constructor
    · exact Rat.add_nonneg ha hv
    · exact Rat.add_nonneg (Rat.mul_nonneg ha hv) hx

theorem pack_count (as : List Entry) (ok : ∀ a ∈ as, Good D a) :
    IsCount (pack as).size := by
  induction as with
  | nil => exact zero_count
  | cons a as ih =>
    have rest := fun j (hj : j ∈ as) => ok j (List.mem_cons_of_mem _ hj)
    exact add_count (ok a List.mem_cons_self).1 (ih rest)

/-- Iterated superadditivity, including the budget for distinct children. -/
theorem pack_cost (as : List Entry) (ok : ∀ a ∈ as, Good D a) (fit : (pack as).size ≤ D.N) :
    3*((pack as).cost + debt (pack as).log) + D.q*(D.N-(pack as).size)*pairs as
       ≤ 3*D.P (pack as).size := by
  induction as with
  | nil =>
    simp only [pack,zero,pairs,debt,D.empty]
    grind
  | cons a as ih =>
    obtain ⟨na,ha,_,ca⟩ := ok a List.mem_cons_self
    have rest := fun j (hj : j ∈ as) => ok j (List.mem_cons_of_mem _ hj)
    obtain ⟨sz,hx⟩ := pack_positive as rest
    change a.size+(pack as).size ≤ D.N at fit
    have old := ih rest (by grind)
    have step := D.merge _ _ na (pack_count as rest) ha sz fit
    have room := Rat.mul_nonneg (Rat.mul_nonneg D.edges ha) hx
    simp only [pack,join,pairs,append_debt]
    grind

/-- Induction over arbitrary finite decorated block trees. -/
theorem telescope {a : Entry} (built : Built D a) : Good D a := by
  induction built with
  | leaf =>
    have := D.order
    have := zero_count
    simp only [Good,zero,debt,D.empty]
    grind
  | @fork a b h₁ h₂ fit ia ib =>
    obtain ⟨na,ha,_,ca⟩ := ia
    obtain ⟨nb,hb,_,cb⟩ := ib
    have step := D.merge _ _ na nb ha hb fit
    have := add_count na nb
    have aux : 0 ≤ D.N-a.size-b.size := by grind
    have pos := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg D.edges ha) hb) aux
    simp only [Good,join,append_debt]
    grind
  | @bridge a c old fit edge ia =>
    obtain ⟨na,ha,_,ca⟩ := ia
    have := add_count na one_count
    simp only [Good,extend]
    grind
  | @block as h M E l children hi hl hm hd fit ih =>
    obtain ⟨hv,hx⟩ := pack_positive as ih
    have hpos : 0 ≤ h := by grind
    have old := pack_cost as ih (by grind)
    have step := D.merge _ _ hi (pack_count as ih) hpos hv fit
    have := add_count hi (pack_count as ih)
    have slack := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg D.edges
      (show 0 ≤ h-3*M by grind)) hv) (show 0 ≤ D.N-h-(pack as).size by grind)
    have extra := Rat.mul_nonneg (Rat.mul_nonneg D.edges
      (show 0 ≤ D.N-(pack as).size-3*M by grind)) hx
    simp only [Good,nonbridge,debt]
    grind

theorem rank_nonneg (cs : List Charge) : 0 ≤ rankSum cs := by
  induction cs with
  | nil => unfold rankSum; grind
  | cons c cs ih =>
    have := c.positive
    rw [rankSum]
    grind

/-- If every charge gave a strictly smaller upper estimate than H, then the
    sum of the charges would exceed the allowed total. -/
theorem strict_sum (cs : List Charge) (L R : Rat)
    (bad : ∀ c ∈ cs, c.rank*R < L*c.gap) :
    rankSum cs*R ≤ L*debt cs ∧ (0 < rankSum cs → rankSum cs*R < L*debt cs) := by
  induction cs with
  | nil => simp only [rankSum,debt]; grind
  | cons c cs ih =>
    have hc := bad c List.mem_cons_self
    have ht := (ih (fun j hj => bad j (List.mem_cons_of_mem _ hj))).1
    rw [rankSum,debt]
    grind

/-- A single witness block for any positive total cycle rank. The inequality
    is (9) multiplied by that block's positive cycle rank. -/
theorem one_block {a : Entry} {HT : Rat} (built : Built D a) (full : a.size=D.N)
    (upper : HT ≤ a.cost) (cyclic : 0 < rankSum a.log) :
    ∃ c ∈ a.log, c.rank*HT ≤ c.rank*D.P D.N - rankSum a.log*c.gap := by
  have h := (telescope built).2.2.2
  rw [full] at h
  have budget : debt a.log ≤ D.P D.N-HT := by grind
  have w := Rat.mul_le_mul_of_nonneg_left budget (rank_nonneg a.log)
  apply Classical.byContradiction
  intro contra
  have fail : ∀ c ∈ a.log, c.rank*(D.P D.N-HT)<rankSum a.log*c.gap := by
    intro c hc
    have hn : ¬(c.rank*HT ≤ c.rank*D.P D.N - rankSum a.log*c.gap) :=
      fun hit => contra ⟨c,hc,hit⟩
    grind
  have x := (strict_sum a.log _ _ fail).2 cyclic
  grind

/-- The bridge budget identity for S. Here 6S is used to avoid divisions. -/
def s6 (n j : Rat) := j*(j+1)*(3*n-2*j-1)

theorem sum_merge (N a b : Rat) :
    s6 (N+1) (a+b) - s6 (N+1) a - s6 (N+1) b=6*a*b*(N-a-b) := by
  unfold s6
  grind

theorem sum_symmetry (N h : Rat) :
    s6 (N+1) N - s6 (N+1) h = s6 (N+1) (N-h) := by
  unfold s6
  grind

/-- Exact local algebra from (5) to the charge in (9). -/
theorem loss_identity (q sh th k t drow d : Rat) :
    (q*sh-th) - (q*(k+t*drow)-d) = q*(sh-k-t*drow)-th+d := by
  grind

/-- Width-ell multiple of the witness bound. The parameter T is T_N,
    s is S_N and y is T_h-d. -/
def bound (N s T B y ell L : Rat) :=
  ell*(2*(N+L)*s-T) - L*(2*(N+L)*B-y)

/-- Exact expansion and inequality (10), without any division. -/
theorem increment (N s T B y ell u : Rat) (hu : 0 ≤ u) (hy : y ≤ 2*N*B) :
    bound N s T B y ell (ell+u) ≤
      bound N s T B y ell ell + 2*u*ell*(s-2*B) - 2*B*u^2 := by
  have aux := Rat.mul_nonneg hu (show 0 ≤ 2*N*B-y by grind)
  unfold bound
  grind

private theorem square (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- A division-free version of both branches of the quadratic majorant.
    U may be an overestimate of S_N - 2B. -/
theorem quadratic (N s T B y ell u U : Rat)
    (hu : 0 ≤ u) (he : 0 < ell) (hb : 0 < B) (hy : y ≤ 2*N*B)
    (hU : s-2*B ≤ U) :
    2*B * (bound N s T B y ell (ell+u) - bound N s T B y ell ell) ≤
      ell^2 * (max 0 U)^2 := by
  have base := increment N s T B y ell u hu hy
  have um : s-2*B ≤ max 0 U := by rw [Rat.max_def]; split <;> grind
  have hu' : 0 ≤ 2*u*ell :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu) (by grind)
  have slope := Rat.mul_le_mul_of_nonneg_left um hu'
  have improve :
      bound N s T B y ell (ell+u)-bound N s T B y ell ell ≤
      2*u*ell*(max 0 U)-2*B*u^2 := by grind
  have best := Rat.mul_le_mul_of_nonneg_left improve (show 0 ≤ 2*B by grind)
  have gap := square (2*B*u-ell*(max 0 U))
  grind

/-- Strict loss as soon as the normalized slope is negative and u>0. -/
theorem extra_rank (N s T B y ell u z : Rat)
    (hu : 0 ≤ u) (he : 0 < ell) (hb : 0 < B) (hy : y ≤ 2*N*B)
    (hU : 2*(s-2*B) ≤ -z) :
    bound N s T B y ell (ell+u) ≤ bound N s T B y ell ell - u*ell*z := by
  have base := increment N s T B y ell u hu hy
  have dec := Rat.mul_le_mul_of_nonneg_left hU
    (Rat.mul_nonneg hu (show 0 ≤ ell by grind))
  have sq := Rat.mul_nonneg (show 0 ≤ B by grind) (square u)
  grind

/-- The two forms of the small-block grouping in the finite certificate. -/
theorem larger_denominator (N s T B y ell ell₀ L H : Rat)
    (he : 0 < ell) (hi : ell ≤ ell₀) (hl : 0 ≤ L)
    (ht : 0 ≤ 2*(N+L)*B-y) (h : ell*H ≤ bound N s T B y ell L) :
    ell₀*H ≤ bound N s T B y ell₀ L := by
  unfold bound at *
  have h1 := Rat.mul_nonneg hl ht
  have h2 : H ≤ 2*(N+L)*s-T := by
    apply Rat.le_of_mul_le_mul_left _ he
    grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ ell₀-ell by grind)
  grind

theorem smaller_rank (N s T B y ell ell₀ L H : Rat)
    (he : 0 < ell) (hi : ell ≤ L) (hL : L ≤ ell₀) (hs : B ≤ s)
    (ht : 0 ≤ 2*(N+L)*B-y) (h : ell*H ≤ bound N s T B y ell L) :
    ell₀*H ≤ bound N s T B y ell₀ ell₀ := by
  unfold bound at *
  have h1 := Rat.mul_nonneg (show 0 ≤ L-ell by grind) ht
  have h2 : H ≤ 2*(N+L)*(s-B)-T+y := by
    apply Rat.le_of_mul_le_mul_left _ he
    grind
  have h3 := Rat.mul_nonneg (show 0 ≤ ell₀-L by grind) (show 0 ≤ s-B by grind)
  have h4 : H ≤ 2*(N+ell₀)*(s-B)-T+y := by grind
  have h5 := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ ell₀ by grind)
  grind

#print axioms Lollipop.Blocks.telescope
#print axioms Lollipop.Blocks.one_block
#print axioms Lollipop.Blocks.quadratic
#print axioms Lollipop.Blocks.smaller_rank

end Lollipop.Blocks
