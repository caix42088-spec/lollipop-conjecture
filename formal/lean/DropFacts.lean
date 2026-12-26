import DropR
namespace Lollipop.RecSpec.Drop
open Network Assembly Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E F : List (Edge V)} {b : Piece E} {v r : V}

theorem parts (hv : v ∈ b.ports) :
    ∃ R, (b.ports.erase v).Perm (W b v ++ R) := by
  have a := (List.perm_cons_erase hv).filter (near b v)
  rw [List.filter_cons,show near b v v=false by simp [near],ite_eq_right (by decide)] at a
  exact ⟨_,(List.filter_append_perm (near b v) (b.ports.erase v)).symm.trans
    (a.symm.append (List.Perm.refl _))⟩

theorem len_eq (hv : v ∈ b.ports) :
    ((b.ports.erase v).length:Rat) = width b := by
  have := congrArg (fun n : Nat => (n:Rat)) (List.perm_cons_erase hv).length_eq
  rw [List.length_cons] at this
  unfold width;grind

theorem bound (c : Connected E) (simple : Simple E) (hv : v ∈ b.ports) (hr : r ∈ W b v)
    (f : Connected (left b v r)) {d : Nat} (ld : (W b v).length=d)
    (hp : 0<width b) (dp : 0<d) (cap : (d:Rat) ≤ width b)
    {prev : Bound} (lim : Holds f (J b v hr) prev) : DropFacts c b d v prev := by
  have pp : 0 < (d:Rat) := Rat.natCast_pos.mpr dp
  have len : ((J b v hr).ports.length:Rat)=width b := len_eq hv
  have cast : ((W b v).length:Rat)=(d:Rat) := by rw [ld]
  have perm : b.ports.Perm (v::(J b v hr).ports) := List.perm_cons_erase hv
  have inc := fun j (hj : j ∈ (J b v hr).ports) => increase c simple hv hr f len cast hp pp hj
  have same := fun i (hi : i ∈ (J b v hr).ports) j (hj : j ∈ (J b v hr).ports) =>
    rayleigh c simple hv hr f hi hj
  have del : Dsum c b v = total (J b v hr).ports (resistance c v) := by
    rw [Dsum,Census.total_perm perm,cons_total,resistance_diagonal];grind
  have one (j : V) (hj : j ∈ (J b v hr).ports) :
      (d:Rat)*width b*(resistance c v j-prev.M) ≤ width b-d+1 := by
    have a : total (W b v) (fun i => resistance f i j) ≤ total (W b v) (fun _ => prev.M) :=
      sum_le_on _ (fun i hi => lim.diam i (subW hi) j hj)
    rw [sum_constant,cast] at a
    have p := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt hp)
    have t := inc j hj
    grind
  obtain ⟨R,perm'⟩ := parts hv
  have rep : (J b v hr).ports.Perm (W b v ++ R) := perm'
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have q := pair_le_on _ same
    have a : pairs (resistance f) (J b v hr).ports ≤ prev.K := lim.kir
    rw [Ksum_perm c perm]
    grind
  · intro i hi M upper
    rw [Rat.max_def]
    by_cases e : i=v
    · subst i;split <;> grind
    have hi' : i ∈ (J b v hr).ports := (List.mem_erase_of_ne e).mpr hi
    have q := sum_le_on _ (same i hi')
    have a : total (J b v hr).ports (resistance f i) ≤ prev.D := lim.row i hi'
    have u := upper i hi v hv
    rw [Dsum,Census.total_perm perm,cons_total]
    unfold Dsum
    split <;> grind
  · intro x hx y hy
    by_cases a : x=v
    · subst x
      by_cases z : y=v
      · subst y
        have e := lim.diam r (subW hr) r (subW hr)
        rw [resistance_diagonal] at e
        rw [resistance_diagonal]
        have := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos pp hp)) e
        grind
      exact one y ((List.mem_erase_of_ne z).mpr hy)
    have hx' : x ∈ (J b v hr).ports := (List.mem_erase_of_ne a).mpr hx
    by_cases z : y=v
    · subst y;rw [resistance_symm];exact one x hx'
    have hy' : y ∈ (J b v hr).ports := (List.mem_erase_of_ne z).mpr hy
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (same x hx' y hy') (lim.diam x hx' y hy'))
      (Rat.le_of_lt (Rat.mul_pos pp hp))
    grind
  · have q : total (J b v hr).ports (fun j => (d:Rat)*width b*resistance c v j) ≤
        total (J b v hr).ports (fun j => width b-d+1+width b*total (W b v) (fun i => resistance f i j)) :=
      sum_le_on _ inc
    rw [total_scalar,total_add _ (fun _ => width b-d+1)
      (fun j => width b*total (W b v) (fun i => resistance f i j)),sum_constant,len,
      total_scalar _ (width b) (fun j => total (W b v) (fun i => resistance f i j)),
      sum_swap _ _ (fun j i => resistance f i j),← del] at q
    have z := rowK_simple f (smaller simple b v r) rep len cast hp lim
    unfold Dsum at z q ⊢
    grind
  · intro M upper
    rw [del,← len,← sum_constant]
    exact sum_le_on _ (fun j hj => upper v hv j (List.erase_subset hj))
  · intro M upper
    have w : total (W b v) (resistance c v) ≤ total (W b v) (fun _ => 1) :=
      sum_le_on _ (edgesW c b v)
    have q : total R (resistance c v) ≤ total R (fun _ => M) :=
      sum_le_on _ (fun j hj => upper v hv j (List.erase_subset (perm'.mem_iff.mpr (List.mem_append_right _ hj))))
    have m := rep.length_eq
    rw [List.length_append] at m
    rw [m,Rat.natCast_add,cast] at len
    rw [sum_constant,cast] at w
    rw [sum_constant] at q
    rw [del,Census.total_perm rep,sum_append']
    rw [← len]
    grind

end Lollipop.RecSpec.Drop
