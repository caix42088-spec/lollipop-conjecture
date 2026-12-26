import RecDrop
import RecLower
import FlexibleDiameter

/-! The graph half of the recursive resistance bound. The sole argument
    concerning the smaller graph is the vertex deletion identity. -/
namespace Lollipop.RecSpec
open Network Local Assembly Clip
set_option maxHeartbeats 3500000
variable {V : Type} [DecidableEq V] {E : List (Edge V)}
    {b : Piece E} {i x y v : V} {d h A : Nat} {t : Table}
theorem flex (con : Connected E) (simple : Simple E) (atom : Atom b) (big : 2 ≤ width b) {k d : Nat}
    (few : 2*missing b < ((k:Rat)+1)*(2*(width b+1-d)-k))
    (pos : 0 < (d:Rat)*(width b+1)-2*missing b)
    (hx : x ∈ b.ports) (hy : y ∈ b.ports) :
    let Y : Rat := (d:Rat)*(width b+1)-2*missing b
    4*Y*resistance con x y ≤ 8*(width b+2)+min (2*(k:Rat)) ((k:Rat)+2)*Y := by
  let Y := (d:Rat)*(width b+1)-2*missing b
  let C := 2*(width b+2)/Y

  have eq : C*Y = 2*(width b+2) := Rat.div_mul_cancel (by unfold Y; grind)
  have cn : 0 ≤ C := by apply Rat.le_of_mul_le_mul_right _ (show 0 < Y from pos); grind
  have count := Rat.natCast_le_natCast.mpr (Flexible.count_cut simple b few)
  obtain ⟨w⟩ := line_exists b (voltage con x y) atom
  have size : width b = (w.h:Rat) := by rw [width,w.len]; grind
  have large : 2 ≤ w.h := Rat.natCast_le_natCast.mp (by grind)
  have h := Flexible.interval w (voltage_current con x y) (no_cut atom)
    simple large big Rat.natCast_nonneg cn pos (by unfold Y at eq; grind)
    (Flexible.light (d:Rat) b).length (Flexible.light (d:Rat) b) rfl
    0 w.h (by omega) (by omega) (fun _ _ _ mem => mem)
  have ex := (Flexible.extra_range w (voltage_current con x y) (no_cut atom) large
    0 w.h (by omega) (by omega)).2
  have hi := w.mono (w.loc x) w.h (w.limit x hx)
  have lo := w.mono 0 (w.loc y) (by omega)
  rw [w.recover x hx] at hi
  rw [w.recover y hy,voltage_zero] at lo
  have t : 4*resistance con x y ≤ min (2*(k:Rat)) ((k:Rat)+2)+4*C := by
    unfold resistance
    rw [Rat.min_def]; split <;> grind
  have z := Rat.mul_le_mul_of_nonneg_right t (show 0 ≤ Y from Rat.le_of_lt pos)
  dsimp only
  unfold Y at z eq
  grind



theorem assemble (con : Connected E) (simple : Simple E) (atom : Atom b) (big : 2 ≤ width b)
    (hi : i ∈ b.ports) (hx : x ∈ b.ports) (hy : y ∈ b.ports)
    (bound : ∀ u ∈ b.ports, ∀ w ∈ b.ports, resistance con u w ≤ resistance con x y)
    (deg : ∀ u ∈ b.ports, (d:Rat) ≤ internalDegree b u)
    {prev : Bound} (f : DropFacts con b d v prev) :
    Step (width b) (missing b) d prev (Ksum con b) (Dsum con b i) (resistance con x y)
      (Dsum con b v) := by
  exact ⟨kirchhoff_cycle con atom big,row_cycle con atom big hi,quarter con atom big hx hy,
    dense_end con simple b hx hy,Variation.chord con simple atom big hx hy,
    fun _ _ few p => flex con simple atom big few p hx hy,
    kirchhoff_cap con simple b _ hi _ (fun _ hu _ hw _ => bound _ hu _ hw),
    row_cap con b _ hi _ (fun _ hj _ => bound _ hi _ hj),
    f.kir,f.dist _ hi _ bound,f.diam _ hx _ hy,f.rowK,f.rowM _ bound,f.rowEdge _ bound,
    spectral con simple b deg hi hx hy⟩

theorem irreducible (valid : Valid t) (drop : Deletion V t)
    (con : Connected E) (simple : Simple E) (b : Piece E) {h A : Nat}
    (lo : 2 ≤ h) (hi : h ≤ 20) (w : width b=(h:Rat)) (a : missing b=(A:Rat))
    (atom : Atom b) (ih : Prior V t h) :
    Holds con b (t.block h A) := by
  by_cases zero : A=0
  · subst A
    exact full_step valid con simple b lo hi w a
  have pos : 0 < A := by omega
  obtain ⟨d,v,hv,dl,du,deficit,e,ec,deg,f⟩ := drop con simple b lo hi pos w a atom ih
  obtain ⟨x,hx,y,hy,cap⟩ := attained_max con atom
  obtain ⟨i,root,mx⟩ := min_on b.ports (fun i => -Dsum con b i) v hv
  have big : 2 ≤ width b := by rw [w];exact Rat.natCast_le_natCast.mpr lo
  have step := assemble con simple atom big root hx hy cap deg f
  rw [w,a] at step
  have cover := valid.step lo hi pos (atom_range b lo w a atom) dl du deficit e ec step
  have u : Limits con b (Ksum con b) (Dsum con b i) (resistance con x y) :=
    ⟨Rat.le_refl,fun j hj => by have := mx j hj;grind,cap⟩
  exact u.enlarge cover

theorem prior (valid : Valid t) (drop : Deletion V t) (n : Nat) (hi : n ≤ 21) :
    Prior V t n := by
  induction n with
  | zero => intro E con simple b k j lo lt;omega
  | succ n ih =>
    intro E con simple b k j lo lt w a
    have smaller : Prior V t n := ih (by omega)
    by_cases e : k=n
    · subst k
      apply connected_step valid con simple b lo (by omega) w a
      · intro d l j h₁ h₂ w a; exact smaller con simple d h₁ h₂ w a
      · intro atom big
        exact irreducible valid drop con simple b big (by omega) w a atom smaller
    exact smaller con simple b lo (by omega) w a

theorem connected (valid : Valid t) (drop : Deletion V t)
    (con : Connected E) (simple : Simple E) (b : Piece E) {h A : Nat}
    (lo : 1 ≤ h) (hi : h ≤ 20) (w : width b=(h:Rat)) (a : missing b=(A:Rat)) :
    Holds con b (t.conn h A) :=
  prior valid drop 21 (by decide) con simple b lo (by omega) w a

theorem block (valid : Valid t) (drop : Deletion V t)
    (con : Connected E) (simple : Simple E) (b : Piece E) {h A : Nat}
    (lo : 2 ≤ h) (hi : h ≤ 20) (w : width b=(h:Rat)) (a : missing b=(A:Rat))
    (atom : Atom b) :
    Holds con b (t.block h A) :=
  irreducible valid drop con simple b lo hi w a atom (prior valid drop h (by omega))

#print axioms connected
#print axioms block
end Lollipop.RecSpec
