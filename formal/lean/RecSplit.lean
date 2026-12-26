import AssemblyLarge
import PathWiener
namespace Lollipop.RecSpec
open Network Assembly Local
set_option maxHeartbeats 2400000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {w d b c : Piece E} {r : V}

structure Limits (con : Connected E) (b : Piece E) (K D M : Rat) : Prop where
  kir : Ksum con b ≤ K
  row : ∀ x ∈ b.ports, Dsum con b x ≤ D
  diam : ∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance con x y ≤ M

structure Cut (w b c : Piece E) (r : V) : Prop where
  rb : r ∈ b.ports
  rc : r ∈ c.ports
  bbig : 1 ≤ width b
  cbig : 1 ≤ width c
  cover : ∀ x ∈ w.ports, x ∈ b.ports ∨ x ∈ c.ports
  sum : ∀ f : V → Rat, total b.ports f + total c.ports f = total w.ports f + f r
  edges : edgeCount w = edgeCount b + edgeCount c


def rest (con : Connected E) (s : Sub d w) (r : V) (hr : r ∈ d.ports) : Piece E where
  ports := r::w.ports.filter (fun x => !(d.proj x == r))
  proj x := if d.proj x = r then r else w.proj x
  distinct := List.nodup_cons.mpr ⟨by simp [d.fixes r hr],w.distinct.sublist List.filter_sublist⟩
  port x := by
    split
    · exact List.mem_cons_self
    · next h => simp [w.port,compose con s,h]
  fixes x hx := by
    simp at hx
    rcases hx with rfl|⟨h,z⟩
    · rw [d.fixes _ hr,ite_eq_left rfl]
    · rw [ite_eq_right z,w.fixes _ h]
  retract e he := by
    rcases d.retract e he with h|⟨u,v⟩
    · rw [h]
      split
      · exact .inl rfl
      · exact w.retract e he
    · have l := w.fixes _ (s (d.port e.1))
      have z := w.fixes _ (s (d.port e.2))
      grind

omit [DecidableEq V] in
private theorem split_total (xs : List V) (p : V → Bool) (f : V → Rat) :
    total (xs.filter p) f + total (xs.filter fun x => !(p x)) f = total xs f := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,cons_total] <;> grind

omit [DecidableEq V] in
theorem width_ge {x y : V} (hx : x ∈ b.ports) (hy : y ∈ b.ports) (ne : x ≠ y) :
    1 ≤ width b := by
  have := Rat.natCast_le_natCast.mpr (distinct_two hx hy ne)
  unfold width
  grind

theorem raw_split (con : Connected E) (s : Sub d w) (large : 2 ≤ d.ports.length)
    (small : d.ports.length < w.ports.length) :
    ∃ b c r, Cut w b c r := by
  obtain ⟨x,hx,no⟩ : ∃ x ∈ w.ports, x ∉ d.ports := by
    apply Classical.byContradiction
    intro h
    have sub : w.ports ⊆ d.ports := fun x hx => Classical.byContradiction (fun no => h ⟨x,hx,no⟩)
    have := w.distinct.length_le_of_subset sub
    omega
  let r := d.proj x
  have hr := d.port x
  obtain ⟨y,hy,ne⟩ := another d.distinct large r
  let b := branch con s r hr
  let c := rest con s r hr
  have rb : r ∈ b.ports := branch_root con s hr
  have rc : r ∈ c.ports := List.mem_cons_self
  have xb : x ∈ b.ports := (branch_mem con s hr).mpr ⟨hx,rfl⟩
  have yc : y ∈ c.ports := by simp [c,rest,s hy,d.fixes y hy,ne]
  have nx : x ≠ r := fun e => no (e.symm ▸ hr)
  refine ⟨b,c,r,rb,rc,width_ge xb rb nx,width_ge yc rc ne,?_,?_,?_⟩
  · intro z hz
    by_cases h : d.proj z=r
    · exact .inl ((branch_mem con s hr).mpr ⟨hz,h⟩)
    · right; simp [c,rest,hz,h]
  · intro f
    dsimp only [b,c,rest,branch]
    rw [cons_total]
    have := split_total w.ports (fun x => d.proj x == r) f
    grind
  · unfold edgeCount
    rw [← total_add E (keeps b) (keeps c)]
    apply sum_congr
    intro e he
    dsimp only [b,c,keeps,branch,rest]
    rcases d.retract e he with h|⟨u,v⟩
    · grind
    · have l := w.fixes _ (s (d.port e.1))
      have z := w.fixes _ (s (d.port e.2))
      grind

theorem Cut.swap (t : Cut w b c r) : Cut w c b r := by
  refine ⟨t.rc,t.rb,t.cbig,t.bbig,fun x hx => (t.cover x hx).symm,?_,?_⟩
  · intro f; rw [Rat.add_comm,t.sum]
  · rw [t.edges,Rat.add_comm]

theorem split (con : Connected E) (large : 1 ≤ width w) (non : ¬ Atom w) :
    ∃ b c r, Cut w b c r ∧ width b ≤ width c := by
  have inner : 2 ≤ w.ports.length := Rat.natCast_le_natCast.mp (by unfold width at large;grind)
  have ex : ∃ d : Piece E, Sub d w ∧ 2 ≤ d.ports.length ∧ d.ports.length < w.ports.length := by
    apply Classical.byContradiction
    intro no
    apply non
    refine ⟨inner,?_⟩
    intro d s big
    exact Nat.le_of_not_gt (fun lt => no ⟨d,s,big,lt⟩)
  obtain ⟨d,s,big,lt⟩ := ex
  obtain ⟨b,c,r,t⟩ := raw_split con s big lt
  by_cases h : width b ≤ width c
  · exact ⟨b,c,r,t,h⟩
  exact ⟨c,b,r,t.swap,by grind⟩

theorem Cut.size (t : Cut w b c r) : width w = width b + width c := by
  have h := t.sum (fun _ => 1)
  rw [sum_constant,sum_constant,sum_constant] at h
  unfold width
  grind

theorem Cut.defect (t : Cut w b c r) :
    missing w = missing b + missing c + width b*width c := by
  unfold missing choose rank
  rw [t.size,t.edges]
  grind


variable (con : Connected E)

theorem Cut.left_row (t : Cut w b c r) (x : V) :
    Dsum con w x ≤ Dsum con b x + Dsum con c r + width c * resistance con x r := by
  have left := t.sum (resistance con x)
  have v : total c.ports (resistance con x) ≤
      total c.ports (fun y => resistance con x r + resistance con r y) :=
    sum_le_on _ (fun y _ => resistance_triangle con x r y)
  rw [total_add c.ports (fun _ => resistance con x r) (resistance con r),sum_constant] at v
  unfold Dsum width
  grind

omit [DecidableEq V] in
theorem twice (b : Piece E) : total b.ports (Dsum con b) = 2*Ksum con b := by
  have h := double_sum b.ports (resistance con) (resistance_diagonal con)
  have eq : (fun i j => resistance con i j+resistance con j i) =
      (fun i j => 2*resistance con i j) := by
    funext i j
    rw [resistance_symm con j i]
    grind
  rw [eq,pairs_scalar _ 2 (resistance con)] at h
  exact h

theorem Cut.left_sum (t : Cut w b c r) :
    total b.ports (Dsum con w) ≤ 2*Ksum con b +
      (width b+1)*Dsum con c r+width c*Dsum con b r := by
  have p : total b.ports (Dsum con w) ≤
      total b.ports (fun x => Dsum con b x+Dsum con c r+width c*resistance con r x) := by
    apply sum_le_on
    intro x _
    rw [resistance_symm con r x]
    exact t.left_row con x
  rw [total_add b.ports (fun x => Dsum con b x+Dsum con c r) (fun x => width c*resistance con r x),
    total_add b.ports (Dsum con b) (fun _ => Dsum con c r),sum_constant,
    total_scalar b.ports (width c) (resistance con r),twice] at p
  unfold width Dsum at *
  grind

theorem Cut.kir (t : Cut w b c r) :
    Ksum con w ≤ Ksum con b+Ksum con c+width c*Dsum con b r+width b*Dsum con c r := by
  have left := t.left_sum con
  have right := t.swap.left_sum con
  have add := t.sum (Dsum con w)
  rw [twice] at add
  have base := t.sum (resistance con r)
  rw [resistance_diagonal] at base
  unfold Dsum at *
  grind

theorem Cut.combine (t : Cut w b c r) {K D M k d m : Rat}
    (x : Limits con b K D M) (y : Limits con c k d m) :
    Limits con w (K+k+width c*D+width b*d)
      (D+d+max (width c*M) (width b*m)) (M+m) := by
  have pb : 0 ≤ width b := by have := t.bbig; grind
  have pc : 0 ≤ width c := by have := t.cbig; grind
  refine ⟨?_,?_,?_⟩
  · have := t.kir con
    have := x.kir
    have := y.kir
    have := Rat.mul_le_mul_of_nonneg_left (x.row _ t.rb) pc
    have := Rat.mul_le_mul_of_nonneg_left (y.row _ t.rc) pb
    grind
  · intro i hi
    rw [Rat.max_def]
    rcases t.cover i hi with hb|hc
    · have := Rat.mul_le_mul_of_nonneg_left (x.diam _ hb _ t.rb) pc
      have := t.left_row con i
      have := x.row i hb
      have := y.row r t.rc
      split <;> grind
    · have := Rat.mul_le_mul_of_nonneg_left (y.diam _ hc _ t.rc) pb
      have := t.swap.left_row con i
      have := y.row i hc
      have := x.row r t.rb
      split <;> grind
  · intro i hi j hj
    have := resistance_triangle con i r j
    have l := x.diam _ t.rb _ t.rb
    have q := y.diam _ t.rc _ t.rc
    rw [resistance_diagonal] at l q
    rcases t.cover i hi with a|a <;> rcases t.cover j hj with e|e
    · have := x.diam i a j e;grind
    · have := x.diam i a r t.rb;have := y.diam r t.rc j e;grind
    · have := y.diam i a r t.rc;have := x.diam r t.rb j e;grind
    · have := y.diam i a j e;grind

#print axioms split
#print axioms Cut.combine
end Lollipop.RecSpec
