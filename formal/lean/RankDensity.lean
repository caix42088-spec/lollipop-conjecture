import RankRows
import RankGap

/-! Effective natural density of all four rows. The irrational limit is
    encoded by rational enclosing intervals with endpoint signs. The
    estimates hold for every X past the given cutoff, for every point of
    the enclosing interval, without choosing a real number implementation. -/
namespace Lollipop.Rank.Phase
set_option maxHeartbeats 1800000
variable {q X : Nat} {p : Int}

def close (x y e : Rat) := -e ≤ x-y ∧ x-y ≤ e
def frequency (j X : Nat) := (rows j X:Rat)/(X:Rat)
def density (x : Rat) := (2+x)/7

def all_four (X : Nat) (x ε : Rat) : Prop :=
  close (frequency 1 X) (density x) ε ∧
  close (frequency 2 X) (density x) ε ∧
  close (frequency 3 X) (1-2*density x) ε ∧
  close (frequency 4 X) 0 ε

theorem row_errors (a : Approx q p) (pr : Primitive q p) (hx : q*q ≤ X) :
    let D := 2*(q:Int)+p
    let err := fun j t => 7*(q:Int)*rows j X-t*(X:Int)
    ((-97)*(X:Int) ≤ err 1 D ∧ err 1 D ≤ 97*(X:Int)) ∧
    ((-194)*(X:Int) ≤ err 2 D ∧ err 2 D ≤ 194*(X:Int)) ∧
    ((-139)*(X:Int) ≤ err 3 (7*q-2*D) ∧ err 3 (7*q-2*D) ≤ 139*(X:Int)) ∧
    (0 ≤ err 4 0 ∧ err 4 0 ≤ 42*(X:Int)) := by
  have a₁ := discrepancy (m:=1) (s:=3) a pr (.inl rfl) (.inr rfl) X
  have a₂ := discrepancy (m:=2) (s:=0) a pr (.inr rfl) (.inl rfl) X
  have qa := a.large
  have z := Int.ofNat_le.mpr hx
  rw [Int.natCast_mul] at z
  have qq := Int.mul_nonneg (show 0 ≤ (q:Int) by omega) (show 0 ≤ (q:Int)-11 by omega)
  have x : 7 ≤ X := by grind
  have u := rare_count X
  have sq := Nat.sqrt_le (X+7)
  have y : q ≤ (X+7).sqrt := by
    have h := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt
      (show q*q ≤ X+7 by omega) (Nat.lt_succ_sqrt (X+7)))
    omega
  have g : q*rows 4 X ≤ 6*X := by
    have w := Nat.mul_le_mul y u
    rw [show (X+7).sqrt * (3*(X+7).sqrt)=3*((X+7).sqrt*(X+7).sqrt) by grind] at w
    omega
  have p₄ := Int.ofNat_le.mpr g
  rw [Int.natCast_mul,Int.natCast_mul] at p₄
  have n₄ := Int.mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg (rows 4 X))
  obtain ⟨r₁,r₂,r₃⟩ := row_formulas X
  have h₂ := congrArg (fun k : Nat => (q:Int)*(k:Int)) r₂
  have h₃ := congrArg (fun k : Nat => (q:Int)*(k:Int)) r₃
  simp only [Int.natCast_add] at h₂ h₃
  dsimp only at *
  rw [r₁] at h₂ ⊢
  grind

private theorem to_frequency {j k : Nat} {t : Rat}
    (hx : 0 < X) (hk : 0 < k) (hq : 30*k ≤ q)
    (e : -210*(X:Rat) ≤ 7*(q:Rat)*(rows j X:Rat)-7*(q:Rat)*t*(X:Rat) ∧
      7*(q:Rat)*(rows j X:Rat)-7*(q:Rat)*t*(X:Rat) ≤ 210*(X:Rat)) :
    close (frequency j X) t (1/(k:Rat)) := by
  have kp := Rat.natCast_pos.mpr hk
  have xp := Rat.natCast_pos.mpr hx
  have qk := Rat.natCast_le_natCast.mpr hq
  rw [Rat.natCast_mul, Rat.natCast_ofNat] at qk
  have qp := Rat.natCast_pos.mpr (show 0 < q by omega)
  have id : frequency j X * (X:Rat) = rows j X := Rat.div_mul_cancel (Rat.ne_of_gt xp)
  have a := Rat.mul_le_mul_of_nonneg_right qk (Rat.le_of_lt xp)
  have h := Rat.mul_le_mul_of_nonneg_left e.1 (Rat.le_of_lt kp)
  have g := Rat.mul_le_mul_of_nonneg_left e.2 (Rat.le_of_lt kp)
  have l := Rat.mul_pos (Rat.mul_pos (show (0:Rat)<7 by decide) qp) xp
  have d : 7*(q:Rat)*(rows j X:Rat)-7*(q:Rat)*t*(X:Rat) =
      (frequency j X-t)*(7*(q:Rat)*X) := by rw [← id]; grind
  rw [d] at h g
  have w := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt kp)
  unfold close
  constructor
  · apply Rat.le_of_mul_le_mul_right _ kp
    rw [show -(1/(k:Rat)) * (k:Rat) = -1 by grind]
    apply Rat.le_of_mul_le_mul_right _ l
    grind
  · apply Rat.le_of_mul_le_mul_right _ kp
    rw [w]
    apply Rat.le_of_mul_le_mul_right _ l
    grind

theorem four_rates {k : Nat} (hk : 0 < k) (a : Approx q p) (pr : Primitive q p)
    (hq : 30*k ≤ q) (hx : q*q ≤ X) {x : Rat}
    (lo : (p:Rat)-1 ≤ (q:Rat)*x) (hi : (q:Rat)*x ≤ (p:Rat)) :
    all_four X x (1/(k:Rat)) := by
  obtain ⟨⟨u,v⟩,⟨a₁,b₁⟩,⟨a₂,b₂⟩,⟨a₃,b₃⟩⟩ := row_errors a pr hx
  have lift (i j : Int) (h : i ≤ j) : (i:Rat) ≤ (j:Rat) := Rat.intCast_le_intCast.mpr h
  have xu := lift _ _ u
  have xv := lift _ _ v
  have l₁ := lift _ _ a₁
  have l₂ := lift _ _ a₂
  have l₃ := lift _ _ a₃
  have h₁ := lift _ _ b₁
  have h₂ := lift _ _ b₂
  have h₃ := lift _ _ b₃
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_neg,
    Rat.intCast_ofNat,Rat.intCast_natCast] at xu xv l₁ l₂ l₃ h₁ h₂ h₃
  have e := Rat.mul_le_mul_of_nonneg_right lo (Rat.natCast_nonneg (a:=X))
  have f := Rat.mul_le_mul_of_nonneg_right hi (Rat.natCast_nonneg (a:=X))
  have x₀ : 0 < X := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < q)) hx
  have p₀ := Rat.natCast_pos.mpr x₀
  have eq : 7*density x=2+x := by
    unfold density
    rw [Rat.mul_comm, Rat.div_mul_cancel (by decide : (7:Rat) ≠ 0)]
  have g := congrArg (fun r : Rat => (q:Rat)*r*X) eq
  unfold all_four
  refine ⟨to_frequency x₀ hk hq ?_,to_frequency x₀ hk hq ?_,
    to_frequency x₀ hk hq ?_,to_frequency x₀ hk hq ?_⟩ <;> grind


theorem natural_density (k : Nat) (hk : 0 < k) :
    ∃ q : Nat, 145 ≤ q ∧ 30*k ≤ q ∧
      0 ≤ Gap.lower q ∧ Gap.lower q < Gap.upper q ∧
      Gap.upper q - Gap.lower q = 1/(q:Rat) ∧
      0 ≤ 1+Gap.lower q-5*(Gap.lower q)^2 ∧
      1+Gap.upper q-5*(Gap.upper q)^2 < 0 ∧
      ∀ X : Nat, q*q ≤ X → ∀ x : Rat, Gap.lower q ≤ x → x ≤ Gap.upper q →
        all_four X x (1/(k:Rat)) := by
   obtain ⟨q,p,hq,a,pr⟩ := approximants (145+30*k)
   have q₀ : 145 ≤ q := by omega
   obtain ⟨l,s,w,f,g⟩ := Gap.bracket q q₀
   refine ⟨q,q₀,by omega,l,s,w,f,g,?_⟩
   intro X hx x xl xu
   have id := Rare.index_unique a.large a.positive (.inl a.pell)
   rw [← SmallOrder.K_pivot] at id
   have ep : (p:Rat) = (SmallOrder.K q:Rat)+1 := by
     rw [id,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_ofNat]
   have pos := Rat.natCast_pos.mpr (by omega : 0 < q)
   have w₁ := Rat.mul_le_mul_of_nonneg_right xl (Rat.le_of_lt pos)
   have w₂ := Rat.mul_le_mul_of_nonneg_right xu (Rat.le_of_lt pos)
   unfold Gap.lower at w₁
   unfold Gap.upper at w₂
   rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at w₁ w₂
   exact four_rates hk a pr (by omega) hx (by grind) (by grind)

#print axioms natural_density
end Lollipop.Rank.Phase
