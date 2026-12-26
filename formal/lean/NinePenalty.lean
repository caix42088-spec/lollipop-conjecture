import ResidualPenalty
import ShorterClique
import RankOrdinary
import SmallSparse

namespace Lollipop.Assembly
open Network Local Graph Blocks Forest
set_option maxHeartbeats 5500000
set_option maxRecDepth 13000

namespace Nine
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V}
variable {D : Law} {a : Entry} {A : V → V → Bool}
    {b : Piece E} {i j u v : V}

theorem endpoint (h : Hole b u v) (con : Connected E)
    (five : width b=4) (hi : i ∈ b.ports) (hj : j ∈ b.ports) :
    15*resistance con i j ≤ 7+3*(mark u j+mark v j)-7*mark i j := by
  have f : (b.ports.length:Rat)=5 := by unfold width at five; grind
  have eu := h.source con hi hj h.left
  have ev := h.source con hi hj h.right
  have ei := h.source con hi hj hi
  have ej := h.source con hi hj hj
  dsimp only at eu ev ei ej
  rw [f] at eu ev ei ej
  rw [voltage_zero] at ej
  have ne := h.ne
  unfold resistance
  by_cases eq : i=j
  · subst j
    rw [voltage_zero]
    unfold mark; grind
  have l : mark i u=mark u i := by unfold mark; grind
  have k : mark i v=mark v i := by unfold mark; grind
  have x : mark j u=mark u j := by unfold mark; grind
  have y : mark j v=mark v j := by unfold mark; grind
  rw [l,k] at ei
  rw [x,y] at ej
  simp only [mark,ne,Ne.symm ne,eq,Ne.symm eq,↓reduceIte] at eu ev ei ej ⊢
  split at eu <;> split at ev <;> split at eu <;> split at ev <;> grind

theorem row (h : Hole b u v) (con : Connected E) (five : width b=4)
    (hi : i ∈ b.ports) : Dsum con b i ≤ 34/15 := by
  have f : (b.ports.length:Rat)=5 := by unfold width at five; grind
  have q := sum_le_on b.ports (fun j hj => endpoint h con five hi hj)
  rw [total_scalar b.ports 15 (resistance con i),
    sum_sub b.ports (fun j => 7+3*(mark u j+mark v j)) (fun j => 7*mark i j),
    total_add b.ports (fun _ => 7) (fun j => 3*(mark u j+mark v j)),sum_constant,
    total_scalar b.ports 3 (fun j => mark u j+mark v j),total_scalar b.ports 7 (mark i),
    total_add b.ports (mark u) (mark v), mark_total _ b.distinct u,
    mark_total _ b.distinct v,mark_total _ b.distinct i,ite_eq_left h.left,ite_eq_left h.right,
    ite_eq_left hi,f] at q
  unfold Dsum
  grind


def rCap (h e : Rat) := 2/(h+1-2*e)
def kCap (h e : Rat) := h+e*rCap h e
def dCap (h e : Rat) :=
  if h=4 ∧ e=1 then 34/15 else min (h*(h+2)/6) (h*rCap h e)

theorem caps (g : Census.Valid A vs) {b : Piece (edges A vs)}
    (s : Selected g 8 b i) (small : missing b ≤ 1) :
    Ksum g.con b ≤ kCap (width b) (missing b) ∧
      Dsum g.con b i ≤ dCap (width b) (missing b) := by
  have big := s.large
  obtain ⟨z,ez⟩ := missing_count s.atom s.positive s.cap
  have low : z ≤ 1 := Rat.natCast_le_natCast.mp (by grind)
  have flag : missing b=0 ∨ missing b=1 := by
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> grind
  have radius (x : V) (hx : x ∈ b.ports) (y : V) (hy : y ∈ b.ports) (_ne : x ≠ y) :
      resistance g.con x y ≤ rCap (width b) (missing b) := by
    have pn : 0 < width b+1-2*missing b := by grind
    apply Rat.le_of_mul_le_mul_right _ pn
    unfold rCap
    rw [Rat.div_mul_cancel (by grind)]
    rcases flag with hf|hf
    · have h := complete_end g.con (simple_edges g) b hx hy hf
      rw [hf]; grind
    · have h := dense_end g.con (simple_edges g) b hx hy
      change (width b - missing b)*_ ≤ 2 at h
      rw [hf] at h ⊢
      grind
  obtain ⟨k,d⟩ := s.caps _ radius
  refine ⟨k,?_⟩
  unfold dCap
  split
  next special =>
    obtain ⟨u,hu,v,hv,ne,core⟩ := one_missing g b special.2
    have h : Hole b u v := by
      refine ⟨hu,hv,ne,special.2,?_⟩
      intro x hx y hy xy
      rw [link_eq g b hx hy xy]
      have := core x hx y hy xy
      split <;> split <;> grind
    exact row h g.con special.1 s.root
  · have := s.cycleD
    rw [Rat.min_def]; split <;> grind

def test (j : Nat) : Bool :=
  let x := (j:Rat)
  let B := surplus 8 x (x*(x+1)*(x+2)/12) (x*(x+2)/6)
  decide (12 ≤ B ∧ 220 ≤ 20*B-Budget.T 8 j+deduction x (8-x) 2)

theorem all_j : (List.range 7).all (fun l => test (l+2)) = true := by decide +kernel

theorem stage (j : Nat) {m K D δ : Rat} (hj : 2 ≤ j) (fit : j ≤ 8) (hm : 10 ≤ m)
    (hk : 12*K ≤ (j:Rat)*(j+1)*(j+2))
    (hd : 6*D ≤ (j:Rat)*(j+2)) (dd : 2 ≤ δ) :
    24*m-20 ≤ 2*m*surplus 8 j K D-Budget.T 8 j+deduction j (8-(j:Rat)) δ := by
  have x := List.all_eq_true.mp all_j (j-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hj] at x
  obtain ⟨l,p⟩ := of_decide_eq_true x
  have r : 2 ≤ (j:Rat) := Rat.natCast_le_natCast.mpr hj
  have hi : (j:Rat) ≤ 8 := Rat.natCast_le_natCast.mpr fit
  have y := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ 8-(j:Rat) by grind)
  have q := Rat.mul_nonneg (show 0 ≤ (j:Rat)+1 by grind) (show 0 ≤ (j:Rat) by grind)
  have w := Rat.mul_nonneg (show 0 ≤ 8-(j:Rat) by grind) (show 0 ≤ (j:Rat) by grind)
  have z := Rat.mul_le_mul_of_nonneg_right dd
    (show 0 ≤ choose ((j:Rat)+1)+(8-(j:Rat))*j by unfold choose; grind)
  have b : 12 ≤ surplus 8 j K D := by unfold surplus at *; grind
  have t := Rat.mul_nonneg (show 0 ≤ m-10 by grind) (show 0 ≤ surplus 8 j K D-12 by grind)
  unfold surplus deduction at *
  grind

theorem debit (con : Connected E) (atom : Atom b) (u : Estimate b)
    (eu : u.δ=delta b) (big : 2 ≤ width b) (fit : width b ≤ 8)
    (order : D.N=8) (q : D.q=2*(E.length:Rat))
    (path : ∀ j : Nat, D.P j = D.q*S 8 j-Budget.T 8 j)
    (hm : 10 ≤ (E.length:Rat)) :
    24*(E.length:Rat)-20 ≤ D.P (width b)-value D b u := by
  obtain ⟨k,⟨i,hi,d⟩,_⟩ := canonical_sums con u
  have hk := kirchhoff_cycle con atom big
  have hd := row_cycle con atom big hi
  rw [← k] at hk
  rw [← d] at hd
  have dd : 2 ≤ u.δ := by rw [eu,delta,Rat.max_def]; split <;> grind
  rw [width_count atom] at hk hd big fit
  have tax := stage (hNat b) (Rat.natCast_le_natCast.mp big)
    (Rat.natCast_le_natCast.mp fit) hm hk hd dd
  rw [value,base,width_count atom,path,order,q]
  unfold surplus deduction at tax
  grind

theorem paid (g : Census.Valid A vs) {bs : List (Piece (edges A vs))}
    {b : Piece (edges A vs)}
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=8)
    (path : ∀ j : Nat, D.P j = D.q*S 8 j-Budget.T 8 j)
    (s : Selected g 8 b i)
    (one : ((edges A vs).length:Rat)-8-rank b=1) :
    let h := width b
    let m := ((edges A vs).length:Rat)
    Census.HT g ≤ 2*m*(S 8 8-surplus 8 h (Ksum g.con b) (Dsum g.con b i))-
       Budget.T 8 8+(Budget.T 8 (hNat b)-deduction h (8-h) (delta b)) -
       (24*m-20) := by
  have hit : Solves (edges A vs) (Census.time g) := hittingTime_equation g.con
  obtain ⟨big,ranks⟩ := block_loss hit g.con par tr cov full
  obtain ⟨c,hc,u,hd,cr,cg⟩ := listed tr mem s.large
  have found := (assemble hit g.con par tr).found
  obtain ⟨l,r,e⟩ := List.append_of_mem hc
  have eq1 : rankSum (l++r)=1 := by
    rw [e,append_rank,rankSum] at ranks
    rw [append_rank]
    grind
  have eq2 : debt (l++r)=debt a.log-c.gap := by
    rw [e,append_debt,append_debt,debt]; grind
  have hm : 10 ≤ ((edges A vs).length:Rat) := by
    have pr := s.positive
    have p : 9 < (edges A vs).length := Rat.natCast_lt_natCast.mp (by grind)
    exact Rat.natCast_le_natCast.mpr (by omega : 10 ≤ (edges A vs).length)
  have tax : (100*(24*((edges A vs).length:Rat)-20))*rankSum (l++r)
      ≤ 100*debt (l++r) := by
    apply Residual.add_loss
    intro x hx
    have hr := rank_le hx
    have h' : x ∈ a.log := by
      rw [e];simp only [List.mem_append,List.mem_cons] at hx ⊢; grind
    obtain ⟨d,_,v,atb,dd,_,lg,fit,re,cap,loss,_⟩ := found x h'
    rw [loss]
    have z := debit g.con atb v dd lg (by grind) order par.edges path hm
    have := Rat.mul_le_mul_of_nonneg_left (show x.rank ≤ 1 by grind)
      (show 0 ≤ 24*((edges A vs).length:Rat)-20 by grind)
    grind
  rw [eq1,eq2] at tax
  obtain ⟨eq,⟨j,hj,eq'⟩,maxi⟩ := canonical_sums g.con u
  have r : u.D = Dsum g.con b i := by
    have l := s.maximum j hj
    have z := maxi i s.root
    unfold Dsum at *
    grind
  have ke : u.K = Ksum g.con b := eq
  rw [value,base,hd,order,r,ke] at cg
  have hs := path (hNat b)
  rw [← width_count s.atom] at hs
  change Census.HT g + debt a.log ≤ D.P D.N at big
  rw [order,show (8:Rat)=((8:Nat):Rat) by rfl,path] at big
  rw [hs] at cg
  rw [par.edges] at cg big
  dsimp only
  unfold deduction surplus
  grind


def check (h e z : Nat) : Bool :=
  let x := (h:Rat)
  let l := choose x-(e:Rat)
  let L := l+z
  let m := 8+L
  let B := surplus 8 x (kCap x e) (dCap x e)
  let Y := Budget.T 8 h-deduction x (8-x) (max 2 (x-e))
  let H := (Short.target 8).value
  decide (l ≤ 0 ∨ 2*(z:Rat) > (8-x)*(8-x-1) ∨
    Blocks.bound 8 (S 8 8) (Budget.T 8 8) B Y l L < l*H ∨
    (z=1 ∧ 2*m*(S 8 8-B)-Budget.T 8 8+Y-(24*m-20) < H))

theorem verified : (List.range 7).all (fun j => (List.range 2).all (fun e =>
    (List.range 15).all (fun z => check (j+2) e (z+1)))) = true := by decide +kernel


theorem exclude (h e z : Nat) {K D l H F m : Rat}
    (big : 2 ≤ h) (fit : h ≤ 8) (miss : e ≤ 1) (he : F=e)
    (pos : 0 < l) (rank : l=choose h-F) (mass : m-8-l=z)
    (left : 0 < z) (right : (z:Rat) ≤ choose (8-(h:Rat)))
    (k : K ≤ kCap h F) (d : D ≤ dCap h F) (high : Rank.Near.threshold 9 ≤ H)
    (main : l*H ≤ Blocks.bound 8 (S 8 8) (Budget.T 8 8)
      (surplus 8 h K D) (Budget.T 8 h-deduction h (8-(h:Rat)) (max 2 ((h:Rat)-F))) l (m-8))
    (single : m-8-l=1 →
      H ≤ 2*m*(S 8 8-surplus 8 h K D)-Budget.T 8 8+
        (Budget.T 8 h-deduction h (8-(h:Rat)) (max 2 ((h:Rat)-F)))-(24*m-20)) :
    False := by
  subst F
  have hj : 2 ≤ (h:Rat) := Rat.natCast_le_natCast.mpr big
  have hf : (h:Rat) ≤ 8 := Rat.natCast_le_natCast.mpr fit
  have q := Rat.mul_nonneg (show 0 ≤ (h:Rat)-2 by grind) (show 0 ≤ 8-(h:Rat) by grind)
  unfold choose at right
  have small : z ≤ 15 := Rat.natCast_le_natCast.mp (by grind)
  have v := List.all_eq_true.mp verified (h-2) (List.mem_range.mpr (by omega))
  have w := List.all_eq_true.mp v e (List.mem_range.mpr (by omega))
  have x := List.all_eq_true.mp w (z-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel big,Nat.sub_add_cancel left] at x
  have certificate := of_decide_eq_true x
  have n : 0 < (z:Rat) := Rat.natCast_pos.mpr left
  have a := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ 8-(h:Rat) by grind)
  have le : surplus 8 h (kCap h e) (dCap h e) ≤ surplus 8 h K D := by unfold surplus; grind
  have p : 0 ≤ m := by grind
  have s := Rat.mul_le_mul_of_nonneg_left le p
  have t := Rat.mul_le_mul_of_nonneg_left s (show 0 ≤ m-8 by grind)
  have eq := Short.target_eq 8 (by omega)
  change Rank.Near.threshold 9 = _ at eq
  rw [eq] at high
  have hz := Rat.mul_le_mul_of_nonneg_left high (Rat.le_of_lt pos)
  rw [← rank,show l+(z:Rat)=m-8 by grind] at certificate
  unfold Blocks.bound at main certificate
  rcases certificate with c|c|c|⟨rfl,c⟩ <;> grind

end Nine

variable {V : Type} [DecidableEq V] {vs : List V} {A : V → V → Bool}
    {D : Law} {a : Entry}

theorem nine_penalty (g : Census.Valid A vs) {bs : List (Piece (edges A vs))}
    {b : Piece (edges A vs)} {i : V}
    (tr : Tree (E:=edges A vs) D vs bs a) (cov : Covers bs) (mem : b ∈ bs)
    (par : Parameters (edges A vs) vs D)
    (full : a.size=D.N) (order : D.N=8)
    (path : ∀ j : Nat, D.P j = D.q*S 8 j-Budget.T 8 j)
    (s : Selected g 8 b i) (high : Rank.Near.threshold 9 ≤ Census.HT g) (small : missing b ≤ 1) :
    ((edges A vs).length:Rat)-8-rank b = 0 := by
  obtain ⟨e,he⟩ := missing_count s.atom s.positive s.cap
  have em : e ≤ 1 := Rat.natCast_le_natCast.mp (by grind)
  obtain ⟨k,d⟩ := Nine.caps g s small
  have tot : rank b ≤ ((edges A vs).length:Rat)-8 := s.total
  have mm : 8 ≤ (edges A vs).length := Rat.natCast_le_natCast.mp (by have := s.positive; grind)
  have c : IsCount (((edges A vs).length:Rat)-8) := count_sub
    (show IsCount ((edges A vs).length:Rat) from ⟨_,rfl⟩)
    (show IsCount (8:Rat) from ⟨8,rfl⟩) (by have := s.positive; grind)
  obtain ⟨z,equ⟩ := count_sub c s.integer tot
  by_cases ze : z=0
  · subst z; grind
  have large := s.large
  have fit : width b ≤ 8 := s.fit
  have upper : ((edges A vs).length:Rat)-8-rank b ≤ choose (8-width b) := s.residual
  have w := width_count s.atom
  rw [w] at k d large fit upper
  rw [equ] at upper
  apply False.elim
  apply Nine.exclude (hNat b) e z (Rat.natCast_le_natCast.mp large)
    (Rat.natCast_le_natCast.mp fit) em he s.positive _ equ (by omega) upper k d high
  · have bnd := s.numeric.bound
    unfold delta at bnd
    change rank b*Census.HT g ≤ Blocks.bound 8 (S 8 8) (Budget.T 8 8)
      (surplus 8 (hNat b) (Ksum g.con b) (Dsum g.con b i))
      (Budget.T 8 (hNat b)-deduction (hNat b) (8-(hNat b:Rat))
        (max 2 (width b-missing b))) (rank b) (((edges A vs).length:Rat)-8) at bnd
    rw [w] at bnd
    exact bnd
  · intro one
    have q := Nine.paid g tr cov mem par full order path s one
    dsimp only at q
    rw [show delta b = max 2 (width b-missing b) by rfl,w] at q
    exact q
  · unfold missing
    rw [w]; grind

#print axioms nine_penalty


end Lollipop.Assembly

