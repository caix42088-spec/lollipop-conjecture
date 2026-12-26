import RankRare

/-! Rational phases for density estimates. For a whole prefix through X,
    any positive solution r(Y,P)=-5 with Y≥3X gives the *exact* pivot
    as the quotient nP / Y. This avoids real-valued fractional parts. -/
namespace Lollipop.Rank.Phase
set_option maxHeartbeats 2000000

structure Approx (q p : Int) : Prop where
  large : 11 ≤ q
  positive : 0 < p
  pell : r q p = -5

variable {q p Y P n k : Int}

theorem bounds (a : Approx q p) : q ≤ 2*p ∧ 5*p ≤ 3*q := by
  obtain ⟨l,h⟩ := Rare.range a.large a.positive (.inl a.pell)
  omega

theorem determinant (a : Approx q p) (b : Approx Y P) (h : q ≤ Y) :
    -2*Y ≤ q*(q*P-p*Y) ∧ q*(q*P-p*Y) ≤ 2*Y := by
  obtain ⟨x,_⟩ := bounds a
  obtain ⟨y,_⟩ := bounds b
  have pq := a.large
  have lo : 0 < Y*Y := Int.mul_pos (by omega) (by omega)
  have e : (p*Y-q*P)*(5*(p*Y+q*P)-q*Y)=5*(Y*Y-q*q) := by
    have e₁ := congrArg (fun z : Int => Y^2*z) a.pell
    have e₂ := congrArg (fun z : Int => q^2*z) b.pell
    unfold r at e₁ e₂
    grind
  have f := Int.mul_nonneg (show 0 ≤ Y-q by omega) (show 0 ≤ Y+q by omega)
  have g := Int.mul_le_mul_of_nonneg_right x (show 0 ≤ Y by omega)
  have i := Int.mul_le_mul_of_nonneg_left y (show 0 ≤ q by omega)
  have j : 0 < q*Y := Int.mul_pos (by omega) (by omega)
  have t : 4*q*Y ≤ 5*(p*Y+q*P)-q*Y := by grind
  have d : 0 ≤ p*Y-q*P := by
    apply Int.le_of_mul_le_mul_right _ (show 0 < 5*(p*Y+q*P)-q*Y by grind)
    grind
  have u := Int.mul_le_mul_of_nonneg_left t d
  have v := Int.mul_nonneg (show 0 ≤ q by omega) d
  have s := Int.sq_nonneg q
  constructor
  · apply Int.le_of_mul_le_mul_left _ (show 0 < Y by omega)
    grind
  · grind

theorem phase_bounds (b : Approx Y P) (hn : 11 ≤ n) (fit : 3*n ≤ Y)
    (hk : n ≤ 2*k) (a : 0 ≤ r n k) (c : r n (k+1) < 0) :
    0 ≤ n*P-k*Y ∧ n*P-k*Y < Y := by
  have pp := (bounds b).1
  have np := Int.mul_le_mul_of_nonneg_left pp (show 0 ≤ n by omega)
  have ky := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ Y by omega)
  have big := Int.mul_pos (show 0 < n by omega) (show 0 < Y by omega)
  have id (l : Int) : (n*P-l*Y)*(5*(l*Y+n*P)-n*Y)=Y^2*r n l+5*n^2 := by
    have f := congrArg (fun z : Int => n^2*z) b.pell
    unfold r at *
    grind
  have sq := Int.sq_nonneg Y
  have z := Int.sq_nonneg n
  have f := Int.mul_nonneg sq a
  have g := Int.mul_le_mul_of_nonneg_left (show r n (k+1) ≤ -1 by omega) sq
  have t := Int.mul_nonneg (show 0 ≤ Y-3*n by omega) (show 0 ≤ Y+3*n by omega)
  have nn := Int.mul_pos (show 0 < n by omega) (show 0 < n by omega)
  constructor
  · apply Int.le_of_mul_le_mul_right _ (by grind : 0 < 5*(k*Y+n*P)-n*Y)
    rw [id k]
    grind
  · have e : n*P-(k+1)*Y < 0 := by
      apply Int.lt_of_mul_lt_mul_right _ (by grind : 0 ≤ 5*((k+1)*Y+n*P)-n*Y)
      rw [id (k+1)]
      grind
    grind

theorem exact_pivot (b : Approx Y P) (hn : 11 ≤ n) (fit : 3*n ≤ Y) :
    pivot n = n*P / Y := by
  obtain ⟨l,_,u,v⟩ := pivot_bounds hn
  have e := phase_bounds b hn fit l u v
  have pos : 0 < Y := by omega
  have a := (Int.le_ediv_iff_mul_le pos).mpr (show pivot n*Y ≤ n*P by omega)
  have c := (Int.ediv_lt_iff_lt_mul pos).mpr (show n*P < (pivot n+1)*Y by grind)
  omega

def mainTerm (n Y P k m : Int) :=
  7*(n*P-k*Y)-m*(2*Y+P)

theorem switch_identity (b : Approx Y P) (n k m : Int) :
    7*Y^2*(r n k-3*m*k) =
      n*(10*P-Y)*mainTerm n Y P k m+10*m*n-
      35*(n*P-k*Y)^2+21*m*Y*(n*P-k*Y)-35*n^2 := by
  have f := congrArg (fun z : Int => n^2*z) b.pell
  have g := congrArg (fun z : Int => n*m*z) b.pell
  unfold r at *
  unfold mainTerm
  grind

theorem switch_error {m s : Int} (b : Approx Y P) (hn : 11 ≤ n) (fit : 3*n ≤ Y)
    (hz : 0 ≤ n*P-k*Y ∧ n*P-k*Y < Y) (c : m=1 ∨ m=2) (e : s=0 ∨ s=3) :
    let E := 7*Y^2*(r n k-3*m*k+s)-n*(10*P-Y)*mainTerm n Y P k m
    (-120)*Y^2 ≤ E ∧ E ≤ 120*Y^2 := by
  have i := switch_identity b n k m
  have y : 0 ≤ Y := by omega
  have z := Int.sq_nonneg (n*P-k*Y)
  have a := Int.mul_nonneg (show 0 ≤ Y-(n*P-k*Y) by omega) (show 0 ≤ Y+(n*P-k*Y) by omega)
  have d := Int.mul_nonneg y hz.1
  have f := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hz.2) y
  have g := Int.mul_nonneg (show 0 ≤ Y-n by omega) (show 0 ≤ Y+n by omega)
  have w := Int.mul_nonneg y (show 0 ≤ Y-1 by omega)
  have h := Int.sq_nonneg n
  dsimp only
  rcases c with rfl|rfl <;> rcases e with rfl|rfl <;> grind

theorem phase_switch {m s : Int} (b : Approx Y P) (hn : 11 ≤ n) (fit : 3*n ≤ Y)
    (hz : 0 ≤ n*P-k*Y ∧ n*P-k*Y < Y) (c : m=1 ∨ m=2) (e : s=0 ∨ s=3) :
    (r n k < 3*m*k-s → n*mainTerm n Y P k m ≤ 30*Y) ∧
    (3*m*k-s ≤ r n k → -30*Y ≤ n*mainTerm n Y P k m) := by
  obtain ⟨lo,hi⟩ := switch_error b hn fit hz c e
  have v := (bounds b).1
  have h : 0 < 10*P-Y := by omega
  have a := Int.mul_le_mul_of_nonneg_left (by omega : 4*Y ≤ 10*P-Y) (by omega : 0 ≤ 30*Y)
  have q : 0 ≤ 7*Y^2 := Int.mul_nonneg (by decide) (Int.sq_nonneg _)
  constructor
  · intro l
    have f := Int.mul_nonneg q (by omega : 0 ≤ -(r n k-3*m*k+s))
    apply Int.le_of_mul_le_mul_left _ h
    grind
  · intro u
    have f := Int.mul_nonneg q (by omega : 0 ≤ r n k-3*m*k+s)
    apply Int.le_of_mul_le_mul_left _ h
    grind

#print axioms phase_switch
end Lollipop.Rank.Phase
