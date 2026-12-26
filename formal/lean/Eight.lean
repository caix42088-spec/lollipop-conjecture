import Classify
/- Order eight. Reduce the search by removing a minimum degree vertex.
   Its remaining seven vertices may be disconnected, so the previous
   census includes every simple graph. -/
namespace Lollipop.Census
open Graph
set_option maxHeartbeats 2500000
variable {V : Type} {A : V → V → Bool} {xs ys : List V}

def lowest (m : Adj) : Bool :=
  m.all (fun r => decide ((m.headD []).count true ≤ r.count true))

theorem minimum (f : V → Nat) (xs : List V) (hx : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l=[]
    · subst l; exact ⟨a,.head _, by simp⟩
    obtain ⟨x,hx,k⟩ := ih h
    by_cases u : f x ≤ f a
    · refine ⟨x,List.mem_cons_of_mem _ hx,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact u
      · exact k _ hy
    · refine ⟨a,.head _,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_not_ge u) (k _ hy)

theorem minCover {pool : List Adj} (c : Covers 7 pool)
    (g : Valid A xs) (sz : xs.length = 8) :
    ∃ ys, ys.Perm xs ∧ ∃ m ∈ pool, ∃ r ∈ rows 7, tab A ys = enlarge m r ∧ lowest (enlarge m r) = true := by
  classical
  let f := fun i => (xs.map (A i)).count true
  obtain ⟨v,hv,sm⟩ := minimum f xs (by intro e; simp [e] at sz)
  have ep := List.perm_cons_erase hv
  have len := ep.length_eq
  rw [List.length_cons] at len
  obtain ⟨zs,ez,hm⟩ := c A g.sym g.diag (xs.erase v) (by omega)
  have e : (v::zs).Perm xs := (List.Perm.cons v ez).trans ep.symm
  have l : (zs.map (A v)).length = 7 := by rw [List.length_map,ez.length_eq]; omega
  have mem := rows_cover (zs.map (A v))
  rw [l] at mem
  refine ⟨_,e,_,hm,_,mem,grow g.sym g.diag _ _,?_⟩
  rw [← grow g.sym g.diag]
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  have p (j : V) := List.perm_iff_count.mp (e.map (A j)) true
  change decide (((v::zs).map (A v)).count true ≤ ((v::zs).map (A i)).count true) = true
  rw [p,p]
  exact decide_eq_true (sm i (g.full i))

/-- Compression is used only to transport proposed integer witnesses. -/
def line (r : Nat) : List Nat :=
  [r%16777216,(r >>> 24)%16777216,(r >>> 48)%16777216,(r >>> 72)%16777216,
   (r >>> 96)%16777216,(r >>> 120)%16777216,(r >>> 144)%16777216,r >>> 168]

def base8 (g : Valid A xs) : Prop :=
  HT g < 825 ∨ IsModel A xs 8 5 false ∨ IsModel A xs 8 4 false ∨ IsModel A xs 8 5 true

def minor (m : Adj) : Prop :=
  ∀ {V : Type} {A : V → V → Bool} {xs ys : List V} (g : Valid A xs),
    ys.Perm xs → tab A ys = m → base8 g

/-- A cut, a verified first-step solution, or an explicit relabelling
    to one of the three candidates. -/
def screen (m : Adj) (data : List Nat) : Bool :=
  match data with
  | [] => false
  | 0::s => cutCheck m (s.map (fun z => z == 1))
  | 1::p => p.isPerm (List.range m.length) &&
      let a := reorder m p
      a == form 8 5 false || a == form 8 4 false || a == form 8 5 true
  | d::rs =>
    let h := rs.map line
    agrees d m h && 2 * points m.length h < 1650 * d

theorem minor_ok {m : Adj} {data : List Nat}
    (h : screen m data = true) : minor m := by
  intro V A xs ys g e eq
  cases data with
  | nil => contradiction
  | cons d rs =>
    match d with
    | 0 =>
      exact False.elim (cut_impossible g e (s:=rs.map (fun z => z == 1)) (eq.symm ▸ h))
    | 1 =>
      simp only [screen,Bool.and_eq_true,List.isPerm_iff,Bool.or_eq_true,beq_iff_eq] at h
      obtain ⟨hp,h⟩ := h
      rw [← eq] at hp h
      have hl : (tab A ys).length = ys.length := by simp [tab]
      rw [hl] at hp
      have ex : ∃ ws, ws.Perm xs ∧ tab A ws = reorder (tab A ys) rs := by
        cases ys with
        | nil => have hn := hp.eq_nil; subst rs; exact ⟨[],e,rfl⟩
        | cons y ys => exact ⟨_,(pick_perm _ y hp).trans e,(reorder_tab A _ y hp).symm⟩
      obtain ⟨ws,pw,rw'⟩ := ex
      rcases h with (h|h)|h
      · exact .inr (.inl ⟨_,pw,rw'.trans h⟩)
      · exact .inr (.inr (.inl ⟨_,pw,rw'.trans h⟩))
      · exact .inr (.inr (.inr ⟨_,pw,rw'.trans h⟩))
    | k+2 =>
      have t := below (m:=m) (n:=8) (targets:=[]) (bound:=1650)
        (k+2) (rs.map line) h g e eq g
      rcases t with l|⟨q,mq,_⟩
      · left; grind
      · simp at mq

def eligible (m : Adj) := (rows 7).filter (fun r => lowest (enlarge m r))
def test8 (m : Adj) (ws : Mat Nat) : Bool :=
  each (fun r w => screen (enlarge m r) w) (eligible m) ws

theorem every_witness {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (h : each f as bs = true) : ∀ a ∈ as, ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,h⟩
      · exact ih k x hx

def Screened (m : Adj) : Prop := ∃ ws, test8 m ws = true
theorem at_eight {pool : List Adj} (c : Covers 7 pool) (k : ∀ m ∈ pool, Screened m)
    (g : Valid A xs) (sz : xs.length = 8) : base8 g := by
  obtain ⟨ys,e,m,hm,r,hr,f,v⟩ := minCover c g sz
  obtain ⟨ws,q⟩ := k m hm
  obtain ⟨w,hw⟩ := every_witness q r (List.mem_filter.mpr ⟨hr,v⟩)
  exact minor_ok hw g e f

#print axioms at_eight
end Lollipop.Census
