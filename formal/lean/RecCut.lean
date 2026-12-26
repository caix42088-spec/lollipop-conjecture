import RecSplit
import RecSpec
import ShorterClique
namespace Lollipop.RecSpec
open Network Assembly Local Blocks
set_option maxHeartbeats 2600000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E}
    {t : Table} {h A : Nat} {K D M : Rat}

abbrev Holds (con : Connected E) (b : Piece E) (v : Bound) := Limits con b v.K v.D v.M

omit [DecidableEq V] in
theorem Limits.enlarge {con : Connected E} (x : Limits con b K D M)
    {v : Bound} (c : Covers v K D M) : Holds con b v :=
  ⟨Rat.le_trans x.kir c.1,fun _ hi => Rat.le_trans (x.row _ hi) c.2.1,
    fun _ hi _ hj => Rat.le_trans (x.diam _ hi _ hj) c.2.2⟩

theorem rank_nonneg (con : Connected E) (b : Piece E) (big : 1 ≤ width b) :
    0 ≤ rank b := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil b.ports (by
    intro nil; unfold width at big; rw [nil] at big; simp at big;grind)
  have x : total E (fun e => resistance con (b.proj e.1) (b.proj e.2)) ≤ edgeCount b := by
    apply sum_le_on
    intro e he
    unfold keeps
    split
    · next eq => rw [eq,resistance_diagonal];exact Rat.le_refl
    · next ne =>
      obtain ⟨l,r⟩ := (b.retract e he).resolve_left ne
      rw [l,r]
      exact resistance_edge con he
  rw [block_foster con b r hr] at x
  unfold rank
  grind

theorem params (con : Connected E) (simple : Simple E) (b : Piece E)
    (big : 1 ≤ width b) :
    ∃ h A : Nat, 1 ≤ h ∧ width b=(h:Rat) ∧ missing b=(A:Rat) ∧ 2*A ≤ h*(h-1) := by
  have sz : 2 ≤ b.ports.length := Rat.natCast_le_natCast.mp (by unfold width at big;grind)
  let h := b.ports.length-1
  have hh : 1 ≤ h := by unfold h;omega
  have wh : width b=(h:Rat) := by
    have := congrArg (fun j : Nat => (j:Rat)) (show h+1=b.ports.length by unfold h;omega)
    unfold width;grind
  have cnt (es : List (Edge V)) : IsCount (total es (keeps b)) := by
    induction es with
    | nil => exact zero_count
    | cons e es ih =>
      rw [cons_total]
      apply add_count _ ih
      unfold keeps;split
      · exact zero_count
      · exact one_count
  have nn := rank_nonneg con b big
  have r : IsCount (rank b) := by
    apply count_sub (cnt E)
    · exact ⟨h,wh⟩
    · unfold rank edgeCount at nn;grind
  have f : IsCount (missing b) := by
    apply count_sub _ r (rank_cap simple b)
    rw [wh]
    exact choose_count h
  obtain ⟨A,eq⟩ := f
  refine ⟨h,A,hh,wh,eq,?_⟩
  have e : ((h-1:Nat):Rat) = (h:Rat)-1 := by
    have := congrArg (fun i : Nat => (i:Rat)) (show h-1+1=h by omega)
    grind
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_mul,e]
  unfold missing choose at eq
  rw [wh] at eq
  grind

theorem cut_step (valid : Valid t) (con : Connected E) (simple : Simple E)
    (b : Piece E) {h A : Nat} (lo : 1 ≤ h) (hi : h ≤ 20)
    (w : width b=(h:Rat)) (a : missing b=(A:Rat)) (non : ¬ Atom b)
    (ih : ∀ (d : Piece E) {k j : Nat}, 1 ≤ k → k < h →
      width d=(k:Rat) → missing d=(j:Rat) → Holds con d (t.conn k j)) :
    Holds con b (t.conn h A) := by
  have big : 1 ≤ width b := by rw [w];exact Rat.natCast_le_natCast.mpr lo
  obtain ⟨x,y,r,cut,le⟩ := split con big non
  obtain ⟨u,i,pu,wu,ai,ci⟩ := params con simple x cut.bbig
  obtain ⟨v,j,pv,wv,aj,cj⟩ := params con simple y cut.cbig
  have sub : u ≤ v := Rat.natCast_le_natCast.mp (by grind)
  have he : h=u+v := by
    have sz := cut.size
    rw [w,wu,wv,← Rat.natCast_add] at sz
    exact Rat.natCast_inj.mp sz
  have ae : A=i+j+u*v := by
    have df := cut.defect
    rw [a,ai,aj,wu,wv,← Rat.natCast_add,← Rat.natCast_mul,← Rat.natCast_add] at df
    exact Rat.natCast_inj.mp df
  have xh := ih x pu (by omega) wu ai
  have yh := ih y pv (by omega) wv aj
  have z := cut.combine con xh yh
  rw [wu,wv] at z
  rw [he,ae]
  exact z.enlarge (valid.cut pu sub (by omega) ci cj)


theorem complete_limits (con : Connected E) (simple : Simple E) (b : Piece E)
    (lo : 1 ≤ width b) (zero : missing b=0) :
    Limits con b (width b) (2*width b/(width b+1)) (2/(width b+1)) := by
  have p : 0 < width b+1 := by grind
  have u : ∀ i ∈ b.ports, ∀ j ∈ b.ports, resistance con i j ≤ 2/(width b+1) := by
    intro i hi j hj
    have e := complete_end con simple b hi hj zero
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (by grind)]
    grind
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil b.ports (by
    intro nil; unfold width at lo; rw [nil] at lo; simp at lo; grind)
  refine ⟨?_,?_,u⟩
  · have h := kirchhoff_cap con simple b r hr _ (fun _ hi _ hj _ => u _ hi _ hj)
    unfold missing at zero
    rw [zero] at h
    unfold Ksum
    grind
  · intro i hi
    have h := row_cap con b i hi _ (fun _ hj _ => u i hi _ hj)
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (by grind)]
    have k := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
    rw [Rat.mul_assoc (width b),Rat.div_mul_cancel (by grind)] at k
    unfold Dsum;grind

theorem edge_step (valid : Valid t) (con : Connected E) (simple : Simple E)
    (b : Piece E) {A : Nat} (w : width b=1) (a : missing b=(A:Rat)) :
    Holds con b (t.conn 1 A) := by
  have p := rank_nonneg con b (by grind)
  have z : missing b=0 := by
    have := Rat.natCast_nonneg (a:=A)
    unfold missing choose at a ⊢
    rw [w] at a ⊢
    grind
  have eq : A=0 := Rat.natCast_inj.mp (by rw [← a,z];rfl)
  have e := complete_limits con simple b (by grind) z
  rw [w,show (2:Rat)*1/(1+1)=1 by grind,show (2:Rat)/(1+1)=1 by grind] at e
  rw [eq]
  exact e.enlarge valid.edge

theorem full_step (valid : Valid t) (con : Connected E) (simple : Simple E)
    (b : Piece E) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 20)
    (w : width b=(h:Rat)) (a : missing b=0) : Holds con b (t.block h 0) := by
  have e := complete_limits con simple b (by have := Rat.natCast_le_natCast.mpr lo;grind) a
  rw [w] at e
  exact e.enlarge (valid.full lo hi)

theorem atom_range (b : Piece E) {h A : Nat} (lo : 2 ≤ h)
    (w : width b=(h:Rat)) (a : missing b=(A:Rat)) (atom : Atom b) :
    2*A < h*(h-1) := by
  have p := rank_positive atom (by rw [w]; exact Rat.natCast_le_natCast.mpr lo)
  have e : ((h-1:Nat):Rat) = (h:Rat)-1 := by
    have := congrArg (fun i : Nat => (i:Rat)) (show h-1+1=h by omega)
    grind
  apply Rat.natCast_lt_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_mul,e]
  unfold missing choose at a
  rw [w] at a
  grind

theorem connected_step (valid : Valid t) (con : Connected E) (simple : Simple E)
    (b : Piece E) {h A : Nat} (lo : 1 ≤ h) (hi : h ≤ 20)
    (w : width b=(h:Rat)) (a : missing b=(A:Rat))
    (ih : ∀ (d : Piece E) {k j : Nat}, 1 ≤ k → k < h →
      width d=(k:Rat) → missing d=(j:Rat) → Holds con d (t.conn k j))
    (atomCase : Atom b → 2 ≤ h → Holds con b (t.block h A)) :
    Holds con b (t.conn h A) := by
  by_cases small : h=1
  · subst h; exact edge_step valid con simple b w a
  by_cases atom : Atom b
  · have big : 2 ≤ h := by omega
    exact (atomCase atom big).enlarge (valid.direct big hi (atom_range b big w a atom))
  exact cut_step valid con simple b lo hi w a atom ih

#print axioms cut_step
#print axioms connected_step
end Lollipop.RecSpec
