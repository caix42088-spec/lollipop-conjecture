/-
  Ordered bridge charges and the merge list for a rank-zero limb.
  Zero-size joins do not enter the list. Every remaining join records
  its two positive integer sizes, before any numerical comparison.
-/
import AssemblyBranch
import AssemblyTransfer
namespace Lollipop.Assembly.Forest
open Network Local Blocks
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V} {D : Law}
  {b d : Piece E} {r v : V} {P : Rat → Rat} {t γ : Rat}

abbrev Joins := List (Rat × Rat)
def loss (P : Rat → Rat) (z : Rat × Rat) := P (z.1+z.2)-P z.1-P z.2
def prod (z : Rat × Rat) := z.1*z.2
def ValidJoin (t : Rat) (z : Rat × Rat) :=
  IsCount z.1 ∧ IsCount z.2 ∧ 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 ≤ t

structure Schedule (E : List (Edge V)) (vs : List V) (P : Rat → Rat) (t γ : Rat) : Prop where
  empty : P 0 = 0
  step : ∀ a, IsCount a → 0 ≤ a → a+1 ≤ t →
    P (a+1)-P a = (a+1)*((vs.length:Rat)-1-a)*max (2*a+1) (2*(E.length:Rat)-2*a-1)
  nn : 0 ≤ γ
  margin : γ = 0 ∨ γ ≤ 2*((E.length:Rat)-2*t+1)

noncomputable def bridgeDiff (con : Connected E) (bs : List (Piece E)) (x y : V) :=
  total bs (fun p => hittingTime con (p.proj x) (p.proj y)) -
  total bs (fun p => hittingTime con (p.proj y) (p.proj x))

structure Bill (con : Connected E) (vs : List V) (P : Rat → Rat) (t : Rat)
    (bs : List (Piece E)) (ms : Joins) (w : Rat) : Prop where
  valid : ∀ z ∈ ms, ValidJoin t z
  exactCost : total bs (routed (hittingTime con) vs) + total ms (loss P) = P w
  cap : total ms prod ≤ choose w

structure Branches (con : Connected E) (vs : List V) (P : Rat → Rat) (b : Piece E)
    (r : V) (t γ : Rat) (bs : List (Piece E)) (ms : Joins) : Prop where
  bill : Bill con vs P t bs ms (width b)
  cover : ∀ e ∈ E, total bs (fun p => keeps p e) = keeps b e
  direction : γ ≠ 0 → ∀ x, b.proj x = r → ∀ y,
    (if b.proj y = r then 0 else γ) ≤ bridgeDiff con bs x y
  tight : ms = [] → ∃ xs, Limb b r xs

structure Merged (con : Connected E) (vs : List V) (P : Rat → Rat) (b : Piece E) (γ : Rat)
    (bs : List (Piece E)) (ms : Joins) : Prop where
  bill : Bill con vs P (outside vs b) bs ms (outside vs b)
  cover : Covers (b::bs)
  advantage : γ = 0 ∨ ∀ x ∈ b.ports, ∀ y, y ∉ b.ports → γ ≤ bridgeDiff con bs x y
  cross_le : cross vs b ≤ total ms prod
  tight : ms = [] → ∃ r xs, Chain b r xs

def meld (a b : Rat) (ms : Joins) := if a = 0 ∨ b = 0 then ms else (a,b)::ms

omit [DecidableEq V] in
theorem meld_sum (a b : Rat) (ms : Joins) (f : Rat × Rat → Rat)
    (z : a = 0 ∨ b = 0 → f (a,b) = 0) :
    total (meld a b ms) f = f (a,b) + total ms f := by
  unfold meld
  split
  · rw [z (by assumption)]; grind
  · exact cons_total _ _ _

theorem bill_join {con : Connected E} {a c : Rat}
    {bs cs : List (Piece E)} {ms ns : Joins} (sch : Schedule E vs P t γ)
    (l : Bill con vs P t bs ms a) (r : Bill con vs P t cs ns c)
    (ac : IsCount a) (cc : IsCount c) (ha : 0 ≤ a) (hc : 0 ≤ c) (fit : a+c ≤ t) :
    Bill con vs P t (bs++cs) (meld a c (ms++ns)) (a+c) := by
  refine ⟨?_,?_,?_⟩
  · have valid : ∀ z ∈ ms++ns, ValidJoin t z := by
      intro z hz
      exact (List.mem_append.mp hz).elim (l.valid z) (r.valid z)
    unfold meld
    split
    · exact valid
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨ac,cc,by simp;grind,by simp;grind,fit⟩
      · exact valid z hz
  · have zero : a = 0 ∨ c = 0 → loss P (a,c) = 0 := by
      have := sch.empty
      unfold loss
      simp only
      rintro (h|h) <;> subst_vars <;> simp [Rat.zero_add,Rat.add_zero] <;> grind
    rw [meld_sum _ _ _ _ zero,sum_append',sum_append']
    have := l.exactCost
    have := r.exactCost
    unfold loss at *
    grind
  · rw [meld_sum _ _ _ prod (by unfold prod; grind),sum_append']
    have := l.cap
    have := r.cap
    unfold choose at *
    change a*c+_ ≤ _
    grind

omit [DecidableEq V] in
theorem join_steps {con : Connected E} {bs cs : List (Piece E)} {x y : V} :
    bridgeDiff con (bs++cs) x y = bridgeDiff con bs x y + bridgeDiff con cs x y := by
  unfold bridgeDiff
  rw [sum_append',sum_append']; grind

omit [DecidableEq V] in
theorem bridge_steps {con : Connected E} {bs : List (Piece E)} {x y : V} :
    bridgeDiff con (d::bs) x y = (hittingTime con (d.proj x) (d.proj y) -
      hittingTime con (d.proj y) (d.proj x)) + bridgeDiff con bs x y := by
  unfold bridgeDiff
  rw [cons_total,cons_total]; grind

end Lollipop.Assembly.Forest
