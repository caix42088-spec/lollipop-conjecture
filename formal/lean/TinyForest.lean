import TinyBound
import Bounded
namespace Lollipop.Assembly
open Network Local Graph Forest Blocks
set_option maxHeartbeats 3300000
namespace Tiny
private theorem pay {N m L t : Rat} {ms : Joins}
    (valid : ∀ z ∈ ms, ValidJoin t z) (ne : ms ≠ [])
    (fit : t ≤ N) (den : t ≤ m) (le : L ≤ rate N m t) (nn : 0 ≤ margin N m t L) :
    margin N m t L ≤ total ms (loss (outwardP N m))-L*total ms prod := by
  induction ms with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨ia,ib,pa,pb,hab⟩ := valid z List.mem_cons_self
    have arith : 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1*z.2=1 ∨ 2 ≤ z.1*z.2) := by
      obtain ⟨i,ei⟩ := ia
      obtain ⟨j,ej⟩ := ib
      rw [ei] at pa
      rw [ej] at pb
      rw [ei,ej]
      have x := Rat.natCast_pos.mp pa
      have y := Rat.natCast_pos.mp pb
      refine ⟨Rat.natCast_le_natCast.mpr x,Rat.natCast_le_natCast.mpr y,?_⟩
      have q := Nat.mul_pos x y
      rw [← Rat.natCast_mul]
      by_cases e : i*j=1
      · left; rw [e]; rfl
      · right; exact Rat.natCast_le_natCast.mpr (by omega : 2 ≤ i*j)
    have hd : margin N m t L ≤ loss (outwardP N m) z - L * prod z := by
      unfold prod
      rw [← Rat.mul_assoc]
      exact finite_margin (B:=L) arith.1 arith.2.1 hab fit den arith.2.2 (by unfold rate at le;grind)
    rw [cons_total,cons_total]
    by_cases e : zs=[]
    · subst zs; simp only [total,List.map_nil,List.sum_nil]; grind
    have tail := ih (fun w hw => valid w (List.mem_cons_of_mem _ hw)) e
    grind

private theorem force {N m B t X q H U G Z : Rat} {ms : Joins}
    (valid : ∀ z ∈ ms, ValidJoin t z)
    (fit : t ≤ N) (den : t ≤ m) (non : 0 ≤ min B (rate N m t))
    (nn : 0 ≤ margin N m t (min B (rate N m t)))
    (high : Z ≤ H) (score : H ≤ G + U + B*X)
    (bill : G + total ms (loss (outwardP N m)) = outwardP N m t)
    (cross : X ≤ total ms prod) (cap : X ≤ q)
    (strict : outwardP N m t + U + (B-min B (rate N m t))*q <
      Z + margin N m t (min B (rate N m t))) : ms=[] := by
  apply Classical.byContradiction
  intro ne
  let L := min B (rate N m t)
  have l : L ≤ rate N m t ∧ L ≤ B := by unfold L; rw [Rat.min_def];split <;> grind
  have c := Rat.mul_le_mul_of_nonneg_left cross non
  have f := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ B-L by grind)
  have d := pay valid ne fit den l.1 nn
  unfold L at f
  grind

variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
  {g : Census.Valid A vs} {b : Piece (edges A vs)} {i r : V} {N : Nat}
  {D : Law}

theorem chain (s : Selected g N b i) (len : vs.length=N+1)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g)
    (par : Parameters (edges A vs) vs D) (single : Single vs b)
    (one : missing b=0 ∨ missing b=1)
    (check : OK N (width b) (missing b) (Rank.Near.threshold (N+1))) :
    ∃ r xs, Chain b r xs ∧
      (missing b=1 → ∃ z ∈ b.ports, z ≠ r ∧
        ∀ x ∈ b.ports, ∀ y ∈ b.ports, x ≠ y → (A x y = true ↔ ¬((x=z ∧ y=r) ∨ (x=r ∧ y=z)))) := by
  have h := single.rank_eq
  rw [len] at h
  have m : (N:Rat)+choose (width b)-missing b = ((edges A vs).length:Rat) := by unfold missing;grind
  have ext := outside_eq b len
  dsimp only [OK] at check
  rw [m,← ext] at check
  obtain ⟨positive,heavy,den,large,_,sm,non,nn,strict,ord⟩ := check
  have sch := outward_schedule (E:=edges A vs) len heavy
  obtain ⟨bs,ms,a⟩ := merged g.con (simple_edges g) par single s.atom sch
  have hbound := route_bound g.con g.nd g.full b bs _ a.cover a.advantage
  change Census.HT g ≤ _ at hbound
  have cap := global s single one sch.nn large sm positive
  have big := s.large
  have e : ms=[] := by
    refine force a.bill.valid (by grind) den non nn high ?_ a.bill.exactCost a.cross_le
      (cross_cap b big) strict
    exact (fun {a b c d e : Rat} (h : a ≤ b+c) (k : c ≤ e+d) => (by grind : a ≤ b+e+d)) hbound cap
  obtain ⟨r,xs,ch⟩ := a.tight e
  refine ⟨r,xs,ch,?_⟩
  intro miss
  obtain ⟨u,v,d,rv,c⟩ := get_root s one ch.root
  refine ⟨v,d.hv,Ne.symm rv,c miss ?_⟩
  apply Classical.byContradiction
  intro ru
  have paid := a.bill.exactCost
  rw [e] at paid
  change total bs (routed (hittingTime g.con) vs) + 0 = _ at paid
  rw [chain_charge g.con single ch,d.score g.con s.large ch.root rv _ sch.nn,
    show mark u r = 0 by simp [mark,Ne.symm ru],
    show (b.ports.length:Rat)=width b+1 by unfold width;grind] at hbound
  have := ord miss
  grind
end Tiny


variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs : List V}
    {b : Piece (edges A vs)} {i : V} {N : Nat} {D : Law}

theorem tiny_forest (g : Census.Valid A vs) (len : vs.length=N+1) (hn : 8 ≤ N) (hs : N ≤ 36)
    (high : Rank.Near.threshold (N+1) ≤ Census.HT g) (par : Parameters (edges A vs) vs D)
    (s : Selected g N b i) (one : missing b ≤ 1) (eq : ((edges A vs).length:Rat)-N-rank b=0)
    (ok : Tiny.test N (hNat b) (Budget.lift (missing b)) = true) :
    Census.InFamilies A vs (N+1) := by
  have single : Single vs b := by refine ⟨g.nd,g.full,?_⟩; rw [len]; grind
  obtain ⟨k,hk⟩ := missing_count s.atom s.positive s.cap
  rw [hk,Budget.lift_cast] at ok
  have z : missing b=0 ∨ missing b=1 := by
    have t : k ≤ 1 := Rat.natCast_le_natCast.mp (by grind)
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> grind
  have check := Tiny.data hn hs ok
  rw [← hk,← width_count s.atom,← Short.target_eq _ (by omega)] at check
  obtain ⟨r,xs,ch,del⟩ := Tiny.chain s len high par single z check
  have positive := check.1
  have large := s.large
  have cap := s.cap
  have fit := s.fit
  have pos := s.positive
  have pp : b.ports.length < N+1 := Rat.natCast_lt_natCast.mp (by unfold width at positive; grind)
  have big := s.atom.1
  rcases z with zero|m
  · have model := clique_chain g ch big (zero_missing g b zero)
    rw [len] at model
    refine ⟨.L b.ports.length,?_,model⟩
    simp [Rank.SmallOrder.admitted,Rank.SmallOrder.valid,show N+1<145 by omega]
    omega
  obtain ⟨v,hv,ne,desc⟩ := del m
  have model := chain_model g ch hv ne true (by simpa using desc)
  rw [len] at model
  have p4 : 4 ≤ b.ports.length := by
    have p3 : 3 ≤ b.ports.length := Rat.natCast_le_natCast.mp (by unfold width at large; grind)
    by_cases q : b.ports.length=3
    · unfold missing choose width at m; rw [q] at m;grind
    omega
  refine ⟨.D b.ports.length,?_,model⟩
  simp [Rank.SmallOrder.admitted,Rank.SmallOrder.valid,show N+1<145 by omega]
  omega

#print axioms tiny_forest
end Lollipop.Assembly
