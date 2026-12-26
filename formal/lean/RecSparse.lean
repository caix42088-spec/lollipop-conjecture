import RecActual
import DropParam

/-! A second deletion, at a prescribed vertex, bounds the resistance row
    directly. Foster's identity limits its contribution from incident edges. -/
namespace Lollipop.RecSpec
open Assembly Graph Network Local
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Drop
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {v : V}

theorem row_foster (c : Connected E) (simple : Simple E) (hv : v ∈ b.ports)
    (hp : 0 < width b) (M : Rat) (cap : ∀ x ∈ b.ports, ∀ y ∈ b.ports, resistance c x y ≤ M) :
    let d : Rat := (W b v).length
    (width b+1)*Dsum c b v ≤ 2*(missing b+d)+(width b+1)*(width b-d)*M := by
  have pp : 0 < width b+1 := by grind
  have w : total E (fun e => 2*(keeps b e-star b v (fun _ => 1) e)) ≤
      total E (fun e => (width b+1)*(resistance c (b.proj e.1) (b.proj e.2) -
        star b v (resistance c v) e)) := by
    apply sum_le_on
    intro e _
    have base : b.proj e.1 ≠ b.proj e.2 →
        2 ≤ (width b+1)*resistance c (b.proj e.1) (b.proj e.2) := by
      intro ne
      have low := Rat.mul_le_mul_of_nonneg_right
        (complete_lower c simple b (b.port e.1) (b.port e.2) ne) (Rat.le_of_lt pp)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt pp)] at low
      grind
    have sy := resistance_symm c (b.proj e.1) (b.proj e.2)
    have ze := resistance_diagonal c (b.proj e.2)
    unfold keeps star
    by_cases eq : b.proj e.1 = b.proj e.2
    · rw [eq,ze]
      split <;> split <;> grind
    rw [ite_eq_right eq]
    split
    · next a =>
      rw [ite_eq_right (by grind : b.proj e.2 ≠ v),a]
      grind
    split
    · next a =>
      rw [sy,a]
      grind
    have := base eq
    grind
  rw [total_scalar E 2 (fun e => keeps b e-star b v (fun _ => 1) e),
    total_scalar E (width b+1) (fun e => resistance c (b.proj e.1) (b.proj e.2) -
      star b v (resistance c v) e),
    sum_sub E (keeps b) (star b v (fun _ => 1)),sum_sub E _ (star b v (resistance c v)),
    ← star_sum simple hv,← star_sum simple hv,sum_constant,block_foster c b v hv] at w
  obtain ⟨R,perm⟩ := parts hv
  have q : total R (resistance c v) ≤ total R (fun _ => M) :=
    sum_le_on _ (fun j hj => cap v hv j (List.erase_subset (perm.mem_iff.mpr (List.mem_append_right _ hj))))
  rw [sum_constant] at q
  have z := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt pp)
  have len := len_eq hv
  rw [perm.length_eq,List.length_append,Rat.natCast_add] at len
  dsimp only
  rw [Dsum,Census.total_perm (List.perm_cons_erase hv),cons_total,
    resistance_diagonal,Census.total_perm perm,sum_append']
  unfold missing rank Assembly.choose edgeCount
  rw [show width b-((W b v).length:Rat)=(R.length:Rat) by grind]
  grind

end Drop

namespace Sparse
def cap (h a : Nat) : Nat :=
  match h,a with
  | 6,7 => 60001
  | 6,8 => 75000
  | 7,9 => 66509
  | 7,10 => 85715
  | 8,11 => 73573
  | 11,23 => 156547
  | _,_ => 0

def rowCheck (h a d k m M r : Int) : Bool :=
  decide ((h+1)*((h-d)*M-r)+20000*(a+d) ≤ 0 ∨
    10000*d+(h-d)*M ≤ r ∨
    2*h*(10000*(h+1-d)+k)+h*d*(d-1)*m-20000*(h-d)*(h-d-1) ≤ 2*h*d*r)

def test (N h a : Nat) : Bool :=
  let b := numbers.block h a
  let r := cap h a
  reject N h a b.k r (Medium.S N N) (Medium.S N h) (Medium.T N N) (Medium.T N h)
    (Medium.cutoff N) 0 &&
    every (fun d => if 2 ≤ d then
      let u := numbers.conn (h-1) (a-(h-d))
      rowCheck h a d u.k u.m b.m r
    else true) h

def line (N : Nat) : Bool :=
  ((smallCases[N-8]?).getD []).all (fun z => if 6≤z.2 then test N z.1 z.2 else true)

theorem verified : every (fun i => line (i+8)) 9 = true := by decide +kernel

theorem tested {N h a : Nat} (hn : 8 ≤ N) (cases : small N h a = true) (many : 6 ≤ a) :
    test N h a = true := by
  unfold small at cases
  have up : N-8 < smallCases.length := by
    by_cases t : N-8 < smallCases.length
    · exact t
    rw [List.getElem?_eq_none (by omega)] at cases
    contradiction
  change N-8 < 10 at up
  have p := every_ok verified (by omega : N-8 ≤ 9)
  rw [show N-8+8=N by omega] at p
  have f := List.all_eq_true.mp p (h,a) (List.contains_iff_mem.mp cases)
  simpa only [ite_eq_left many] using f

variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {v : V}
    {h a N d : Nat}

theorem row_bound (con : Connected E) (simple : Simple E) (atom : Atom b)
    (lo : 2 ≤ h) (hi : h ≤ 20) (w : width b=(h:Rat)) (f : missing b=(a:Rat))
    (hv : v ∈ b.ports) (testOK : test N h a = true)
    (base : Holds con b (numbers.table.block h a)) :
    Dsum con b v ≤ unit (cap h a) := by
  obtain ⟨dl,du,_,r,hr,j,m,_⟩ := Drop.any_vertex con simple atom hv lo w f
  let d := (Drop.W b v).length
  have g := every_ok (Bool.and_eq_true_iff.mp testOK).2 du
  rw [ite_eq_left dl] at g
  have l := of_decide_eq_true g
  simp only [← Rat.intCast_le_intCast] at l
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
    Rat.intCast_ofNat] at l
  have pp : 0 < width b := by rw [w];exact Rat.natCast_pos.mpr (by omega)
  have pq : 0 < (d:Rat) := Rat.natCast_pos.mpr (by unfold d;omega)
  have lim := connected valid_numbers (Drop.deletion V _) (Drop.together con atom hv hr)
    (Drop.smaller simple b v r) (Drop.J b v hr) (by omega) (by omega) j m
  have q := Drop.bound con simple hv hr _ (show (Drop.W b v).length=d from rfl)
    pp (by unfold d;omega) (by rw [w];exact Rat.natCast_le_natCast.mpr du) lim
  rw [← decode_unit (cap h a),← decode_unit (numbers.block h a).m] at l
  rcases l with l|l|l
  · have x := Drop.row_foster con simple hv pp _ base.diam
    simp only [Dataset.table,Box.decode] at x
    rw [w,f] at x
    apply Rat.le_of_mul_le_mul_left _ (by rw [w] at pp;grind : 0 < (h:Rat)+1)
    grind
  · have x := q.rowEdge _ base.diam
    simp only [Dataset.table,Box.decode] at x
    rw [w] at x
    unfold d at *
    grind
  · rw [← decode_unit (numbers.conn (h-1) (a-(h-d))).k,
        ← decode_unit (numbers.conn (h-1) (a-(h-d))).m] at l
    have x := q.rowK
    simp only [Dataset.table,Box.decode] at x
    rw [w] at pp x
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pp pq)
    unfold d at *
    grind
 
private theorem cast_max (a b : Int) : ((max a b:Int):Rat) = max (a:Rat) (b:Rat) := by
  simp only [Int.max_def,Rat.max_def,Rat.intCast_le_intCast]; split <;> rfl

private theorem cast_neg {N e W U z B J m : Int} (t : neg N e W U z B J m = true) :
    Neg N e W U z B J m := by
  unfold neg at t
  dsimp only at t
  have c := of_decide_eq_true t
  simp only [← Rat.intCast_lt_intCast] at c
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,
    Rat.intCast_ofNat,cast_max] at c
  exact c

theorem checked (fit : h ≤ N) (testOK : test N h a = true) :
    Reject N h a (10000*(numbers.table.block h a).K) (10000*unit (cap h a))
      (6*S N N) (6*S N h) (6*Budget.T N N) (6*Budget.T N h) (Medium.cutoff N) 0 := by
  simp only [test,reject,Bool.and_eq_true,decide_eq_true_eq] at testOK
  have left := testOK.1.1
  have right := cast_neg testOK.1.2
  simp only [← Rat.intCast_le_intCast] at left
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_natCast,
    Rat.intCast_ofNat,cast_max] at left right
  rw [Medium.path_eq (Nat.le_refl _),Medium.path_eq fit,Medium.tax_eq (Nat.le_refl _),
    Medium.tax_eq fit] at right
  simp only [Dataset.table,Box.decode,decode_unit]
  exact ⟨left,right⟩
end Sparse

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {c : Piece (edges A vs)} {i : V} {N f : Nat}

theorem few_missing (pr : Precise g N c i) (hn : 8 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (hf : missing c=(f:Rat)) (two : 2 ≤ f) (hard : PreciseGrid.hard N (hNat c) f = true) :
    f ≤ 5 := by
  by_cases few : f ≤ 5
  · exact few
  have sm := (range_control (Drop.deletion V _) pr hn high hf two hard).1
  have pass := Sparse.tested hn sm (by omega)
  have s := pr.selected
  have wh := width_count s.atom
  have fi : hNat c ≤ N := Rat.natCast_le_natCast.mp (by have := s.fit;grind)
  obtain ⟨hh,hi,_⟩ := checked_bound hn fi hard
  have u := block valid_numbers (Drop.deletion V _) g.con (simple_edges g) c
    (by omega : 2 ≤ hNat c) hi wh hf s.atom
  have row := Sparse.row_bound g.con (simple_edges g) s.atom
    (by omega : 2 ≤ hNat c) hi wh hf s.root pass u
  have up : N ≤ 36 := by
    simp only [PreciseGrid.hard,Bool.and_eq_true,decide_eq_true_eq] at hard
    omega
  have t := PreciseGrid.cutoff_le hn up
  have target : (Medium.cutoff N:Rat) ≤ 6*Census.HT g := by grind
  have er : 2*rank c=(hNat c:Rat)*((hNat c:Rat)-1)-2*f := by
    unfold missing Assembly.choose at hf
    grind
  have pos := Rat.natCast_pos.mpr (show 0<f by omega)
  have ph := Rat.natCast_pos.mpr (show 0<hNat c by omega)
  have gap : ((edges A vs).length:Rat)-N-rank c < 0 := by
    refine residual_limit pos ph er s.positive target ?_ (Sparse.checked fi pass)
    intro ck cd
    rw [← wh,← hf] at ck
    rw [← wh] at cd
    have z := pr.improved _ _ (by rw [hf];exact pos) u.kir row ck cd
    dsimp only at z
    rw [P_exact,wh,P_exact,hf, show delta c = max 2 ((hNat c:Rat)-f) by
      change max 2 (width c-missing c) = _
      rw [wh,hf]] at z
    rw [show (N:Rat)+(((edges A vs).length:Rat)-N) = ((edges A vs).length:Rat) by grind]
    exact z
  have l := s.total
  grind

#print axioms few_missing


end Lollipop.RecSpec

