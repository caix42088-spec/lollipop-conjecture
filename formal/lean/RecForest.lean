import RecSparse
import TinyForest

/-! For the remaining blocks the cost of removing every branching point
    covers the full error in concentrating the exterior vertices at one root. -/
namespace Lollipop.RecSpec
open Assembly Assembly.Forest Graph Network Local Blocks
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Sparse

def affordable (N h a D M : Int) : Bool :=
  let t := N-h
  let e := 2*N+h*(h-1)-2*a
  let b := e*M+4*D
  decide (0<t ∧ 4*t ≤ e+2 ∧ 2*t ≤ e ∧ 0 ≤ b ∧
    4*b ≤ 10000*(4*h*(e-2*t)-t^2-4*(N+1)))

def price (N h a : Nat) : Bool :=
  let box := numbers.block h a
  decide (2 ≤ h ∧ h ≤ 20) && affordable N h a box.d box.m

def priceLine (N : Nat) : Bool :=
  ((smallCases[N-8]?).getD []).all (fun z => if z.2 ≤ 5 then price N z.1 z.2 else true)

theorem prices : every (fun i => priceLine (i+8)) 9 = true := by decide +kernel

theorem priced {N h a : Nat} (hn : 8 ≤ N) (cases : small N h a = true) (few : a ≤ 5) :
    price N h a = true := by
  unfold small at cases
  have up : N-8 < smallCases.length := by
    by_cases t : N-8 < smallCases.length
    · exact t
    rw [List.getElem?_eq_none (by omega)] at cases
    contradiction
  change N-8 < 10 at up
  have p := every_ok prices (by omega : N-8 ≤ 9)
  rw [show N-8+8=N by omega] at p
  have f := List.all_eq_true.mp p (h,a) (List.contains_iff_mem.mp cases)
  simpa only [ite_eq_left few] using f

theorem price_bound {N h a : Nat} {m t : Rat} (ok : price N h a = true)
    (hm : m=(N:Rat)+Assembly.choose h-a) (ht : t=(N:Rat)-h) :
    let b := numbers.table.block h a
    let B := 2*m*b.M+4*b.D
    2 ≤ h ∧ h ≤ 20 ∧ 0<t ∧ 2*t ≤ m+1 ∧ t ≤ m ∧ 0 ≤ B ∧ B ≤ Tiny.rate N m t := by
  simp only [price,Bool.and_eq_true,decide_eq_true_eq] at ok
  have r := of_decide_eq_true ok.2
  simp only [← Rat.intCast_le_intCast,← Rat.intCast_lt_intCast] at r
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,
    Rat.intCast_ofNat,Rat.intCast_pow] at r
  rw [← decode_unit (numbers.block h a).m,← decode_unit (numbers.block h a).d] at r
  dsimp only [Dataset.table,Box.decode,Tiny.rate]
  unfold Assembly.choose at hm
  rw [hm,ht]
  exact ⟨ok.1.1,ok.1.2,by grind,by grind,by grind,by grind,by grind⟩

theorem paid {N m t B : Rat} {ms : Joins}
    (fit : t ≤ N) (den : t ≤ m) (le : B ≤ Tiny.rate N m t)
    (valid : ∀ z ∈ ms, ValidJoin t z) :
    B*total ms prod ≤ total ms (loss (outwardP N m)) := by
  rw [← total_scalar]
  apply sum_le_on
  intro z hz
  obtain ⟨_,_,pa,pb,hab⟩ := valid z hz
  have q := Rat.mul_nonneg (show 0 ≤ t-z.1-z.2 by grind) (by grind : 0 ≤ t+z.1+z.2)
  have d := Comparison.square (z.1-z.2)
  have f := Rat.mul_nonneg (show 0 ≤ t-z.1-z.2 by grind) (by grind : 0 ≤ N+m-t-z.1-z.2)
  have c : 0 ≤ 2*(N-(z.1+z.2))*(m-(z.1+z.2))-z.1*z.2-(N+1)-B := by
    unfold Tiny.rate at le
    grind
  have k := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos pa pb)) c
  rw [← Forest.merge_identity] at k
  unfold prod loss
  grind

end Sparse

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {g : Census.Valid A vs} {b : Piece (edges A vs)} {i : V} {N f : Nat} {D : Law}

theorem compress (s : Selected g N b i) (len : vs.length=N+1) (hn : 8 ≤ N)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (par : Parameters (edges A vs) vs D) (single : Single vs b)
    (hf : missing b=(f:Rat)) (_two : 2 ≤ f) (few : f ≤ 5) (sm : small N (hNat b) f=true) :
    ∃ r ∈ b.ports, Rank.Near.threshold (N+1) ≤ outwardP N (edges A vs).length (outside vs b) +
      rootScore g.con vs b (reserve (edges A vs).length (outside vs b)) r := by
  have h := single.rank_eq
  rw [len] at h
  have w := width_count s.atom
  have m : ((edges A vs).length:Rat) = (N:Rat)+Assembly.choose (hNat b)-f := by
    rw [← w,← hf]
    unfold missing
    grind
  have t := outside_eq b len
  rw [w] at t
  obtain ⟨lo,hi,pos,heavy,den,nn,le⟩ := Sparse.price_bound (Sparse.priced hn sm few) m t
  have u := block valid_numbers (Drop.deletion V _) g.con (simple_edges g) b lo hi w hf s.atom
  have sch := outward_schedule (E:=edges A vs) len heavy
  obtain ⟨bs,ms,a⟩ := merged g.con (simple_edges g) par single s.atom sch
  have hbound := route_bound g.con g.nd g.full b bs _ a.cover a.advantage
  change Census.HT g ≤ _ at hbound
  obtain ⟨r,hr,_,cap⟩ := transfer_bound g.con single (reserve (edges A vs).length (outside vs b))
    u.row (fun x hx y hy _ => u.diam x hx y hy) pos
  have fit : outside vs b ≤ (N:Rat) := by have := s.large;grind
  have paid := Sparse.paid fit den le a.bill.valid
  have cross := Rat.mul_le_mul_of_nonneg_left a.cross_le nn
  have bill := a.bill.exactCost
  exact ⟨r,hr,by grind⟩

#print axioms compress


end Lollipop.RecSpec

