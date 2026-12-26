import RankNear
import RankTarget

namespace Lollipop.Rank.Near
open Graph.PathHit Graph.PathHit.Correction Rank.SmallOrder
set_option maxHeartbeats 2200000

variable {n p : Nat} {h t C m S Q A D M K N u : Rat}

noncomputable def threshold (n : Nat) := actual n (.D (outside n (Rank.SmallOrder.K n)))

/-- The scalar data at p=h+1 use exactly the tail polynomial from the graph. -/
structure Data (n p : Nat) (h t C m S Q : Rat) : Prop where
  near : Comparison.Near h t C m S
  core : (p:Rat) = h+1
  size : (n:Rat) = (p:Rat)+t
  weight : 6*Q = (2*(n:Rat)+1)*t*(t+1)*(2*t+1)-3*t^2*(t+1)^2-3*(n:Rat)*t*(t+1)

theorem band (a : Data n p h t C m S Q) :
    145 ≤ n ∧ 4 ≤ p ∧ p < n ∧ admitted n (.D p) := by
  have hp := a.core
  have hn := a.size
  have hi := a.near.upper
  have lo := a.near.lower
  have hh := a.near.size
  have u : 145 ≤ n := Rat.natCast_le_natCast.mp (by grind)
  have v : 4 ≤ p := Rat.natCast_le_natCast.mp (by grind)
  have w : p < n := Rat.natCast_lt_natCast.mp (by grind)
  have g : n ≤ 2*p := Rat.natCast_le_natCast.mp (by grind)
  have f : 3*p ≤ 2*n := Rat.natCast_le_natCast.mp (by grind)
  refine ⟨u,v,w,?_⟩
  simp only [admitted,ite_eq_right (by omega : ¬n < 145),entry,Valid,Band]
  omega

theorem benchmark (a : Data n p h t C m S Q) :
    2*(m-1)*S-Q+h*C+t*h^2 < threshold n := by
  obtain ⟨hn,hp,ht,hv⟩ := band a
  have cmp : actual n (.D p) ≤ threshold n := by
    unfold threshold
    by_cases eq : p = outside n (Rank.SmallOrder.K n)
    · rw [eq]; grind
    exact Rat.le_of_lt ((actual_ranking n (by omega)).2.2.2.2.2 p hv eq)
  have l : Rank.value n (.D p) ≤ actual n (.D p) := by
    rw [actual,dite_eq_left hp]
    exact lower_D hp (by omega) _
  have z := scaled_rank (n:=n) (x:=.D p) (show 0 < (p:Int)-2 by omega)
  simp only [Rank.score,Rank.Score.num,Rank.W,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] at z
  have q := a.weight
  have c := a.core
  have s := a.size
  obtain ⟨pos,tp,_,_,_,_,_,_⟩ := Comparison.prelim a.near
  have e : ((Rank.deleted n p:Int):Rat) =
      6*(2*(m-1)*S-Q+h*C+t*h^2) + 6*t*((p:Rat)+1)+12+6*(p:Rat)*t := by
    have m' := a.near.edges
    have s' := a.near.path
    have c' := a.near.clique
    unfold deleted shifted sum6
    dsimp only
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,
      Rat.intCast_ofNat,Rat.intCast_natCast]
    rw [s,c,m']
    have id : (h+1+t)-(h+1)=t := by grind
    rw [id]
    rw [s,c] at q
    have ch := congrArg (fun x : Rat => h*x) c'
    rw [← q, show 3*(h+1+t)-2*t-1=3*h+2+t by grind, ← s',
      show (h+1)*(h+1-1)=2*C by grind]
    grind
  have pp : 0 < (p:Rat)-2 := by have := le_cast hp; grind
  have ht0 := Rat.mul_pos tp (show 0 < (p:Rat) by grind)
  have v : 6*(2*(m-1)*S-Q+h*C+t*h^2) < ((Rank.deleted n p:Int):Rat) := by grind
  have r := Rat.mul_lt_mul_of_pos_left v pp
  have y : 6*(2*(m-1)*S-Q+h*C+t*h^2) < 6*Rank.value n (.D p) := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pp)
    grind
  grind

theorem exclude_high (a : Data n p h t C m S Q) (ha : 20 ≤ A) (hm : 0 ≤ m-A)
    (diam : 4*h*M ≤ 3*A) (hk : K ≤ h+A*M) (hd : D ≤ h*M) :
    2*(m-A)*(S+K+t*D)-Q < threshold n := by
  have h₀ := benchmark a
  have v := high_deficit a.near ha hm diam hk hd
  grind

theorem exclude_small (a : Data n p h t C m S Q) (ha : 2 ≤ A) (ha' : A ≤ 19)
    (hm : 0 ≤ m-A) (hk : (h-A)*(K-h) ≤ 2*A) (hd : (h-A)*D ≤ 2*h) :
    2*(m-A)*(S+K+t*D)-Q-(h-A)*(C+t*h) < threshold n := by
  have h₀ := benchmark a
  have v := small_deficit a.near ha ha' hm hk hd
  grind

/-- Zero or one missing edge, and positive exterior cycle count.
    The inputs are the corresponding block bounds including the slope penalty. -/
theorem clique_limit (a : Data n p h t C m S Q) (e : N=h+t) (hu : 25*t ≤ 12*N)
    (hd : (h+1)*D=2*h)
    (competes : 1000*threshold n ≤ 1000*(2*m*(S+h+t*D)-Q-h*(C+t*h))-7*u*N^3) :
    u < 24 := by
  have b := benchmark a
  obtain ⟨hp,tp,_,_,_,_,_,_⟩ := Comparison.prelim a.near
  have he := a.near.edges
  have hc := a.near.clique
  have du : D ≤ 2 := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < h+1 by grind)
    grind
  have dc := Rat.mul_le_mul_of_nonneg_left du (Comparison.square t)
  have slack := Rat.mul_nonneg (show 0 ≤ h-t by have := a.near.upper; grind)
      (show 0 ≤ 3*h+5*t by grind)
  have q : 2*m*(h+t*D)-h*(C+t*h)-(h*C+t*h^2)=2*h*t+2*t^2*D := by rw [he]; grind
  have bound : 2*(2*h*t+2*t^2*D) ≤ 3*N^2 := by rw [e]; grind
  apply clique_exterior a.near e hu
  grind

theorem deleted_limit (a : Data n p h t C m S Q) (e : N=h+t)
    (hk : (h-1)*(K-h) ≤ 2) (hd : (h-1)*D ≤ 2*h)
    (competes : 1000*threshold n ≤ 1000*(2*(m-1)*(S+K+t*D)-Q-(h-1)*(C+t*h))-7*u*N^3) :
    u < 3 := by
  have b := benchmark a
  have hp := a.near.size
  have he := a.near.edges
  have ht := a.near.lower
  have hc := a.near.clique
  have sq := Comparison.square h
  have cap := small_deficit_budget (K:=K) (A:=1) a.near (by decide) (by decide) (by grind) (by grind) hd
  apply deleted_exterior a.near e
  grind

#print axioms benchmark
#print axioms exclude_high
#print axioms exclude_small
#print axioms clique_limit
#print axioms deleted_limit
end Lollipop.Rank.Near
