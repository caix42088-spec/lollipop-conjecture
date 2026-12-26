import ChampionFormula
import RankGap

/-! An explicit uniform two-term expansion of the first extremal value.
    The same rational interval used for the second manuscript encloses
    (1+sqrt(21))/10. No rational representative of this irrational number
    is assumed. The estimates include both endpoints. -/
namespace Lollipop.Census.Expansion
open Rank.Gap Rank.SmallOrder Graph.PathHit.Correction
set_option maxHeartbeats 3500000

def leading (x : Rat) := (x^2-3*x^4+2*x^5)/6
def nextTerm (x : Rat) := (1-3*x+8*x^3-6*x^4)/6

/-- Polynomial remainders certifying the printed constants. Substituting
    10*x-1 for sqrt(21) makes both differences multiples of 1+x-5*x². -/
theorem constants (x : Rat) :
    6*(6250*leading x-(102+7*(10*x-1))) =
      (1+x-5*x^2)*(-570+150*x+3250*x^2-2500*x^3) ∧
    6*(2500*nextTerm x-(363-67*(10*x-1))) =
      (1+x-5*x^2)*(-80-3400*x+3000*x^2) := by
  unfold leading nextTerm
  constructor <;> grind

private def quintic (n p : Rat) := n^3*p^2-3*n*p^4+2*p^5
private def quartic (n p : Rat) := n^4-3*n^3*p+8*n*p^3-6*p^4
private def low (n p : Rat) := n^3-n*p^2+3*p^3-n^2-2*n*p-3*p^2+11*n-8*p+12

private def Within (x a : Rat) := -a ≤ x ∧ x ≤ a
variable {n p z k u v a b : Rat}

private theorem mult (h : Within u a) (g : Within v b) : Within (u*v) (a*b) := by
  unfold Within at *
  have q := Rat.mul_nonneg (show 0 ≤ a-u by grind) (show 0 ≤ b-v by grind)
  have r := Rat.mul_nonneg (show 0 ≤ a+u by grind) (show 0 ≤ b+v by grind)
  have s := Rat.mul_nonneg (show 0 ≤ a-u by grind) (show 0 ≤ b+v by grind)
  have t := Rat.mul_nonneg (show 0 ≤ a+u by grind) (show 0 ≤ b-v by grind)
  grind

private theorem slope (hn : 1 ≤ n) (kl : 0 ≤ k) (ku : k+1 ≤ n)
    (lo : 0 ≤ n^2+n*k-5*k^2) (hi : n^2+n*(k+1)-5*(k+1)^2 < 0)
    (l : k ≤ z) (h : z ≤ k+1) :
    Within (n^2+n*z-5*z^2) (11*n) := by
  have q := Rat.mul_nonneg (show 0 ≤ z-k by grind) (show 0 ≤ 1 by decide)
  have r := Rat.mul_nonneg (show 0 ≤ k+1-z by grind) (show 0 ≤ n by grind)
  have s := Rat.mul_nonneg (show 0 ≤ z-k by grind) (show 0 ≤ n by grind)
  have t := Rat.mul_nonneg (show 0 ≤ z-k by grind) (show 0 ≤ z+k by grind)
  have w := Rat.mul_nonneg (show 0 ≤ k+1-z by grind) (show 0 ≤ k+1+z by grind)
  unfold Within
  grind

private theorem variation (hn : 1 ≤ n) (hp : Within p n) (hz : Within z n)
    (dist : Within (p-z) 1) (res : Within (n^2+n*z-5*z^2) (11*n))
    (rem : Within (n-z) n) :
    Within (quintic n p-quintic n z+quartic n p-quartic n z) (112*n^3) := by
  let H := n^3-3*n*(p^2+2*p*z+3*z^2)+2*(p^3+2*p^2*z+3*p*z^2+4*z^3)
  let B := -3*n^3+8*n*(p^2+p*z+z^2)-6*(p^3+p^2*z+p*z^2+z^3)
  have id : quintic n p-quintic n z+quartic n p-quartic n z =
      (p-z)*(2*(z*(n-z)*(n^2+n*z-5*z^2))+(p-z)*H+B) := by
    unfold quintic quartic H B
    grind
  have same : Within n n := by unfold Within; grind
  have pz := mult hp hz
  have zz := mult hz hz
  have pp := mult hp hp
  have nnn := mult (mult same same) same
  have ppn := mult pp same
  have pzn := mult pz same
  have zzn := mult zz same
  have ppp := mult pp hp
  have ppz := mult pp hz
  have pzz := mult pz hz
  have zzz := mult zz hz
  have both : Within H (39*n^3) ∧ Within B (51*n^3) := by
    unfold H B
    unfold Within at *
    grind
  have a := mult (mult hz rem) res
  have b := mult dist both.1
  rw [id]
  have inner : Within (2*(z*(n-z)*(n^2+n*z-5*z^2))+(p-z)*H+B) (112*n^3) := by
    unfold Within at *
    grind
  exact (show 1*(112*n^3)=112*n^3 by grind) ▸ mult dist inner

private theorem lower_order (hn : 1 ≤ n) (hp : Within p n) :
    Within (low n p) (42*n^3) := by
  have a : Within n n := by unfold Within;grind
  have nn := mult a a
  have np := mult a hp
  have pp := mult hp hp
  have nnn := mult nn a
  have npp := mult pp a
  have ppp := mult pp hp
  have u := Rat.mul_nonneg (show 0 ≤ n-1 by grind) (show 0 ≤ n by grind)
  have v := Rat.mul_nonneg (show 0 ≤ n-1 by grind) (show 0 ≤ n*n by grind)
  unfold low
  unfold Within at *
  grind

private theorem polynomial (n p : Nat) (hp : 2 ≤ p) :
    6*equation3 n p =
    quintic n p + quartic n p + low n p - 12*(n:Rat)/p := by
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0<p by omega))
  have div (a : Rat) : a/p*(p:Rat)=a := Rat.div_mul_cancel nz
  dsimp only [equation3,sum6,weight6,quintic,quartic,low]
  simp only [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
    Rat.intCast_pow,Rat.intCast_ofNat]
  have q := div (12*(n:Rat))
  have r := div (((n:Rat)-p)*((p:Rat)-1)*((p:Rat)+2))
  apply Rat.le_antisymm
  all_goals
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (show 0<p by omega))
    grind

private theorem reciprocal (hn : 1 ≤ n) (hp : 1 ≤ p) : Within (12*n/p) (12*n^3) := by
  have u := Rat.mul_nonneg (show 0 ≤ n-1 by grind) (show 0 ≤ n by grind)
  have v := Rat.mul_nonneg (show 0 ≤ n-1 by grind) (show 0 ≤ n*n by grind)
  have q := Rat.mul_nonneg (show 0 ≤ n by grind) (show 0 ≤ p-1 by grind)
  have eq : 12*n/p*p=12*n := Rat.div_mul_cancel (by grind)
  have a : 0 ≤ 12*n/p := by apply Rat.le_of_mul_le_mul_right _ (by grind : 0<p);grind
  have b : 12*n/p ≤ 12*n := by apply Rat.le_of_mul_le_mul_right _ (by grind : 0<p);grind
  unfold Within
  grind

private theorem uniform {n p : Nat} (hn : 1 ≤ (n:Rat)) (hp : 2 ≤ p) (fit : p ≤ n)
    (kl : 0 ≤ k) (ku : k+1 ≤ (n:Rat))
    (lo : 0 ≤ (n:Rat)^2+n*k-5*k^2) (hi : (n:Rat)^2+n*(k+1)-5*(k+1)^2 < 0)
    (left : k ≤ (p:Rat)) (right : (p:Rat) ≤ k+1)
    (x : Rat) (xl : k ≤ (n:Rat)*x) (xu : (n:Rat)*x ≤ k+1) :
    Within (equation3 n p-leading x*(n:Rat)^5-nextTerm x*(n:Rat)^4) (28*(n:Rat)^3) := by
  have q := slope hn kl ku lo hi xl xu
  have pp := Rat.natCast_le_natCast.mpr hp
  have cap := Rat.natCast_le_natCast.mpr fit
  have pu : Within (p:Rat) n := by unfold Within; grind
  have zu : Within ((n:Rat)*x) n := by unfold Within;grind
  have e := variation hn pu zu (by unfold Within;grind) q (by unfold Within;grind)
  have a := lower_order hn pu
  have b := reciprocal (p:=(p:Rat)) hn (by grind)
  have g := polynomial n p hp
  have sign := Rat.pow_nonneg (n:=3) (Rat.natCast_nonneg (a:=n))
  have c : 6*leading x*(n:Rat)^5 = quintic n ((n:Rat)*x) := by
    unfold leading quintic;grind
  have d : 6*nextTerm x*(n:Rat)^4 = quartic n ((n:Rat)*x) := by
    unfold nextTerm quartic;grind
  unfold Within at *
  grind

private theorem round_bounds (n : Nat) (hn : 6 ≤ n) :
    K n ≤ winner n ∧ winner n ≤ K n+1 ∧ K n+1 ≤ n ∧
    0 ≤ r n (K n) ∧ r n ((K n:Int)+1) < 0 := by
  by_cases h : n ≤ 10
  · rcases (show n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      decide +kernel
  obtain ⟨_,lt,lo,hi⟩ := pivot_bounds (n:=(n:Int)) (by omega)
  rw [← K_pivot] at lt lo hi
  refine ⟨?_,?_,by omega,lo,hi⟩ <;> unfold winner choose optimum <;>
    rw [← K_pivot] <;> split <;> omega

private theorem interval (n : Nat) (hn : 6 ≤ n) :
    (n:Rat)*lower n = K n ∧ (n:Rat)*upper n = (K n:Rat)+1 ∧
    0 ≤ (n:Rat)^2+n*(K n:Rat)-5*(K n:Rat)^2 ∧
    (n:Rat)^2+n*((K n:Rat)+1)-5*((K n:Rat)+1)^2 < 0 := by
  have pos := Rat.natCast_pos.mpr (show 0 < n by omega)
  obtain ⟨_,_,_,a,b⟩ := round_bounds n hn
  have l := Rat.intCast_nonneg.mpr a
  have u := Rat.intCast_lt_intCast.mpr b
  unfold r at l u
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,
    Rat.intCast_natCast] at l u
  unfold lower upper
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos),
    Rat.mul_comm (n:Rat),Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact ⟨rfl,rfl,l,u⟩

theorem enclosure (n : Nat) (hn : 6 ≤ n) :
    0 ≤ lower n ∧ lower n < upper n ∧ upper n-lower n=1/(n:Rat) ∧
    0 ≤ 1+lower n-5*(lower n)^2 ∧ 1+upper n-5*(upper n)^2 < 0 := by
  obtain ⟨p,q,l,u⟩ := interval n hn
  have pn := Rat.natCast_pos.mpr (show 0 < n by omega)
  have p₂ := Rat.pow_pos (n:=2) pn
  have nn := Rat.natCast_nonneg (a:=K n)
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_left _ pn;grind
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pn);grind
  · unfold upper lower
    rw [Rat.div_def,Rat.div_def,Rat.div_def]
    grind
  · apply Rat.le_of_mul_le_mul_left _ p₂
    rw [show (n:Rat)^2*(1+lower n-5*(lower n)^2) =
        (n:Rat)^2+(n:Rat)*((n:Rat)*lower n)-5*((n:Rat)*lower n)^2 by grind,p]
    grind
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt p₂)
    rw [show (n:Rat)^2*(1+upper n-5*(upper n)^2) =
        (n:Rat)^2+(n:Rat)*((n:Rat)*upper n)-5*((n:Rat)*upper n)^2 by grind,q]
    grind

/-- The remainder is bounded by 28 n³ for every rational point in the
    closed interval of width 1/n, including the five smallest orders. -/
theorem two_terms (n : Nat) (hn : 6 ≤ n) (x : Rat)
    (lo : lower n ≤ x) (hi : x ≤ upper n) :
    let err := actual n (.L (winner n))-leading x*(n:Rat)^5-nextTerm x*(n:Rat)^4
    (-(28*(n:Rat)^3) ≤ err) ∧ err ≤ 28*(n:Rat)^3 := by
  obtain ⟨hp,fit,_⟩ := winner_range hn
  obtain ⟨p,q,l,u⟩ := interval n hn
  obtain ⟨a,b,c,_,_⟩ := round_bounds n hn
  have aa := Rat.natCast_le_natCast.mpr a
  have bb := Rat.natCast_le_natCast.mpr b
  have cc := Rat.natCast_le_natCast.mpr c
  have left := Rat.mul_le_mul_of_nonneg_left lo (Rat.natCast_nonneg (a:=n))
  have right := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a:=n))
  rw [winner_equation3 hn]
  exact uniform (by exact Rat.natCast_le_natCast.mpr (show 1 ≤ n by omega)) hp fit
    Rat.natCast_nonneg (by grind) l u aa (by grind) x (by grind) (by grind)

#print axioms constants
#print axioms enclosure
#print axioms two_terms


end Lollipop.Census.Expansion

