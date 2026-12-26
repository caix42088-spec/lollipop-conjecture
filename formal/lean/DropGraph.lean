import DropList
namespace Lollipop.RecSpec.Drop
open Network Assembly Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E F : List (Edge V)} {b : Piece E} {v r : V}

def keep (b : Piece E) (v r : V) (e : Edge V) := decide (
  b.proj e.1 = b.proj e.2 ∨
  ((b.proj e.1 ≠ v ∨ b.proj e.2 = r) ∧ (b.proj e.2 ≠ v ∨ b.proj e.1 = r)))

def left (b : Piece E) (v r : V) := E.filter (keep b v r)
def J (b : Piece E) (v : V) (hr : r ∈ W b v) : Piece (left b v r) where
  proj i := if b.proj i = v then r else b.proj i
  ports := b.ports.erase v
  distinct := b.distinct.erase v
  port i := by
    split
    · exact subW hr
    next h => exact (List.mem_erase_of_ne h).mpr (b.port i)
  fixes i hi := by
    have n : i ≠ v := by intro e; subst i; exact b.distinct.not_mem_erase hi
    rw [b.fixes _ (List.erase_subset hi),ite_eq_right n]
  retract e he := by
    simp [left,keep] at he
    rcases b.retract _ he.1 with h|⟨l,k⟩
    · rw [h];exact .inl rfl
    · have := he.2;grind

theorem smaller (simple : Simple E) (b : Piece E) (v r : V) : Simple (left b v r) := by
  refine ⟨fun e he => simple.1 e (List.mem_filter.mp he).1,?_⟩
  intro i j ne
  apply Rat.le_trans _ (simple.2 i j ne)
  rw [left,filtered]
  apply sum_le_on
  intro e _
  unfold mark
  split <;> grind

theorem together (con : Connected E) (atom : Atom b) (hv : v ∈ b.ports)
    (hr : r ∈ W b v) : Connected (left b v r) := by
  classical
  let G := left b v r
  intro x y
  let P u := ∃ p, Walk u y p ∧ ∀ e ∈ p, e ∈ G
  have edge (u w : V) (e : (u,w) ∈ G) : P u ↔ P w := by
    constructor
    · rintro ⟨p,t,s⟩
      exact ⟨_,.back t,fun i hi => (List.mem_cons.mp hi).elim (fun a => a ▸ e) (s _)⟩
    · rintro ⟨p,t,s⟩
      exact ⟨_,.next t,fun i hi => (List.mem_cons.mp hi).elim (fun a => a ▸ e) (s _)⟩
  have across (u w : V) (hu : u ∈ b.ports) (hw : w ∈ b.ports) (nu : u ≠ v) (nw : w ≠ v) :
      P u → P w := by
    intro h
    apply Classical.byContradiction
    intro q
    obtain ⟨e,he,l,k,n⟩ := no_cut atom v hv (fun z => decide (P z)) ⟨u,hu,nu,by simp [h]⟩
      ⟨w,hw,nw,by simp [q]⟩
    have m : e ∈ G := by simp [G,left,keep,he,l,k]
    rcases b.retract e he with t|⟨i,j⟩
    · exact n (by rw [t])
    exact n (by rw [i,j,propext (edge _ _ m)])
  simp [W,near] at hr
  have vr : P v ↔ P r := by
    rcases hr.2.2 with t|t
    · exact edge _ _ (by simp [G,left,keep,t,b.fixes _ hv,b.fixes _ hr.1,hr.2.1,Ne.symm hr.2.1])
    · exact (edge r v (by simp [G,left,keep,t,b.fixes _ hv,b.fixes _ hr.1,hr.2.1,Ne.symm hr.2.1])).symm
  have constant (u : V) (hu : u ∈ b.ports) : P u ↔ P r := by
    by_cases n : u=v
    · rw [n];exact vr
    exact ⟨across _ _ hu hr.1 n (Ne.symm hr.2.1),across _ _ hr.1 hu (Ne.symm hr.2.1) n⟩
  have any (u w : V) (e : (u,w) ∈ E) : P u ↔ P w := by
    rcases b.retract _ e with t|⟨l,k⟩
    · exact edge _ _ (by simp [G,left,keep,e,show b.proj u=b.proj w from t])
    · have a := b.port u
      have c := b.port w
      rw [show b.proj u=u from l] at a
      rw [show b.proj w=w from k] at c
      exact (constant u a).trans (constant w c).symm
  have along {u w : V} {p : List (Edge V)} (t : Walk u w p) (s : ∀ e ∈ p, e ∈ E) : P u ↔ P w := by
    induction t with
    | stop => rfl
    | next t ih => exact (any _ _ (s _ List.mem_cons_self)).trans (ih (fun i hi => s i (by simp [hi])))
    | back t ih => exact (any _ _ (s _ List.mem_cons_self)).symm.trans (ih (fun i hi => s i (by simp [hi])))
  obtain ⟨p,t,s⟩ := con x y
  exact (along t s).mpr ⟨[],.stop _,by simp⟩

theorem count (simple : Simple E) (hv : v ∈ b.ports) (hr : r ∈ W b v) :
    edgeCount (J b v hr) + ((W b v).length:Rat) = edgeCount b := by
  rw [degree simple hv,edgeCount,edgeCount,internalDegree]
  change total (E.filter _) _ + _ = _
  rw [filtered, ← total_add]
  apply sum_congr
  intro e _
  simp only [keeps,J,keep,decide_eq_true_eq,pin,mark]
  grind (splits := 16)

theorem energy (simple : Simple E) (hv : v ∈ b.ports) (hr : r ∈ W b v)
    (φ : V → Rat) (fixed : ∀ i, φ (b.proj i)=φ i) :
    let ψ := fun i => φ ((J b v hr).proj i)
    total (left b v r) (test ψ ψ) + total (W b v) (fun i => (φ v-φ i)^2) =
      total E (test φ φ) := by
  dsimp only
  change total (E.filter _) _ + _ = _
  rw [star_sum simple hv,filtered,← total_add]
  apply sum_congr
  intro e _
  simp only [test,J,keep,decide_eq_true_eq,star]
  have a := fixed e.1
  have c := fixed e.2
  grind (splits := 16)

end Lollipop.RecSpec.Drop
