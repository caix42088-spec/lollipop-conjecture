import RankPhase
namespace Lollipop.Rank.Phase
set_option maxHeartbeats 2400000

variable {q p Y P n T m s : Int}

def tag (T q p Y P n : Int) :=
  p*n-q*pivot n+(T*(q*P-p*Y))/Y

def cut (n m s : Int) := r n (pivot n) < 3*m*pivot n-s
instance (n m s : Int) : Decidable (cut n m s) := by unfold cut; infer_instance

theorem drift (a : Approx q p) (b : Approx Y P) (u : q ≤ Y)
    (l : T ≤ n) (v : n < T+q) :
    let E := q*(n*P-pivot n*Y)-tag T q p Y P n*Y
    (-2)*Y ≤ E ∧ E ≤ 3*Y := by
  let d := q*P-p*Y
  have id : q*(n*P-pivot n*Y)-tag T q p Y P n*Y =
      (n-T)*d + T*d%Y := by
    have j := Int.emod_add_mul_ediv (T*d) Y
    rw [show T*d%Y=T*d-Y*(T*d/Y) by omega]
    unfold tag d
    grind
  have y := b.large
  have e := Int.emod_nonneg (T*d) (show Y ≠ 0 by omega)
  have g := Int.emod_lt_of_pos (T*d) (show 0 < Y by omega)
  have bounds : -2*Y ≤ q*d ∧ q*d ≤ 2*Y := determinant a b u
  dsimp only
  rw [id]
  by_cases h : 0 ≤ d
  · have f := Int.mul_le_mul_of_nonneg_right (show n-T ≤ q by omega) h
    have p := Int.mul_nonneg (show 0 ≤ n-T by omega) h
    omega
  · have f := Int.mul_le_mul_of_nonneg_right (show n-T ≤ q by omega) (by omega : 0 ≤ -d)
    have p := Int.mul_nonneg (show 0 ≤ n-T by omega) (by omega : 0 ≤ -d)
    grind

theorem tag_range (a : Approx q p) (b : Approx Y P) (start : q ≤ T)
    (fit : 3*(T+q) ≤ Y) (l : T ≤ n) (v : n < T+q)
    (c : m=1 ∨ m=2) (e : s=0 ∨ s=3) :
    let z := tag T q p Y P n
    (-3) ≤ z ∧ z ≤ q+3 ∧
    (cut n m s → 7*z ≤ m*(2*q+p)+55) ∧
    (¬cut n m s → m*(2*q+p)-55 ≤ 7*z) := by
  have x := a.large
  have y := b.large
  have py : 0 < Y := by omega
  have pq : 0 < q := by omega
  have hn : 11 ≤ n := by omega
  obtain ⟨d,_,r₀,r₁⟩ := pivot_bounds hn
  have hz := phase_bounds b hn (by omega) d r₀ r₁
  obtain ⟨f,g⟩ := drift a b (by omega) l v
  have z₀ := Int.mul_nonneg (Int.le_of_lt pq) hz.1
  have z₁ := Int.mul_lt_mul_of_pos_left hz.2 pq
  have w := determinant a b (by omega)
  have u : -2*Y ≤ q*P-p*Y ∧ q*P-p*Y ≤ 2*Y := by
    have v₁ := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (by omega : 0 ≤ 2*Y)
    constructor <;> apply Int.le_of_mul_le_mul_left _ pq <;> grind
  have err :
      -25*Y ≤ Y*(7*tag T q p Y P n-m*(2*q+p))-q*mainTerm n Y P (pivot n) m ∧
      Y*(7*tag T q p Y P n-m*(2*q+p))-q*mainTerm n Y P (pivot n) m ≤ 25*Y := by
    unfold mainTerm
    rcases c with rfl|rfl <;> grind
  obtain ⟨h₁,h₂⟩ := phase_switch b hn (by omega) hz c e
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · apply Int.le_of_mul_le_mul_right _ py
    omega
  · apply Int.le_of_mul_le_mul_right _ py
    grind
  · intro h
    have h' := h₁ h
    have p : q*mainTerm n Y P (pivot n) m ≤ 30*Y := by
      by_cases z : 0 ≤ mainTerm n Y P (pivot n) m
      · have u := Int.mul_le_mul_of_nonneg_right (show q ≤ n by omega) z
        omega
      · have u := Int.mul_nonneg (Int.le_of_lt pq) (by omega : 0 ≤ -mainTerm n Y P (pivot n) m)
        grind
    apply Int.le_of_mul_le_mul_left _ py
    grind
  · intro h
    unfold cut at h
    have h' := h₂ (by omega)
    have p : -30*Y ≤ q*mainTerm n Y P (pivot n) m := by
      by_cases z : 0 ≤ mainTerm n Y P (pivot n) m
      · have u := Int.mul_nonneg (Int.le_of_lt pq) z
        omega
      · have u := Int.mul_le_mul_of_nonneg_right (show q ≤ n by omega)
          (by omega : 0 ≤ -mainTerm n Y P (pivot n) m)
        grind
    apply Int.le_of_mul_le_mul_left _ py
    grind

def Primitive (q p : Int) := ∃ a b : Int, a*q+b*p=1

theorem tag_injective (a : Primitive q p) {n' : Int}
    (l : T ≤ n) (v : n < T+q) (l' : T ≤ n') (v' : n' < T+q)
    (h : tag T q p Y P n = tag T q p Y P n') : n=n' := by
  obtain ⟨x,y,e⟩ := a
  unfold tag at h
  have id : n-n'=q*(x*(n-n')+y*(pivot n-pivot n')) := by
    have f := congrArg (fun z : Int => z*(n-n')) e
    have g := congrArg (fun z : Int => y*z) h
    grind
  let k := x*(n-n')+y*(pivot n-pivot n')
  change n-n'=q*k at id
  by_cases z : k = 0
  · rw [z,Int.mul_zero] at id; omega
  by_cases t : 0 < k
  · have f := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (by omega : 0 ≤ q)
    omega
  · have f := Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -1) (by omega : 0 ≤ q)
    omega

#print axioms tag_range
#print axioms tag_injective
end Lollipop.Rank.Phase
