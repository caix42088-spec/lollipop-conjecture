/-
  Charge the actual symmetric segment row maximum and actual pair
  sum, retaining the old tree and ledger. One representative then
  works for all admissible substitutions in both (5) and (6).
-/
import AssemblyDeduction
namespace Lollipop.Assembly.Reprice
open Network Local Graph Blocks
set_option maxHeartbeats 2200000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {vs : List V} {D : Law}
  {bs cs : List (Piece E)} {b : Piece E} {a j : Entry} {H : V → V → Rat}

def Data (b : Piece E) : Prop :=
  Atom b ∧ 2 ≤ width b ∧ 0 < rank b ∧ rank b ≤ choose (width b) ∧
    ∃ u : Estimate b, u.δ = delta b ∧ 3*u.M ≤ width b

def Sound (b : Piece E) : Prop := (width b = 1 ∧ rank b = 0) ∨ Data b

omit [DecidableEq V] in
theorem max_row (H : V → V → Rat) (b : Piece E) (atom : Atom b) :
    ∃ i ∈ b.ports, ∀ j ∈ b.ports, total b.ports (W H j) ≤ total b.ports (W H i) := by
  have ex : b.ports ≠ [] := by intro e; have := atom.1; simp [e] at this
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ex
  obtain ⟨i,hi,h⟩ := min_on b.ports (fun i => -total b.ports (W H i)) x hx
  exact ⟨i,hi,fun j hj => by have := h j hj; grind⟩

noncomputable def largest (H : V → V → Rat) (b : Piece E) : Rat := by
  classical
  exact if h : Atom b then total b.ports (W H (Classical.choose (max_row H b h))) else 0

omit [DecidableEq V] in
theorem row_info (H : V → V → Rat) (atom : Atom b) :
    (∃ i ∈ b.ports, largest H b = total b.ports (W H i)) ∧
    ∀ i ∈ b.ports, total b.ports (W H i) ≤ largest H b := by
  unfold largest
  rw [dite_eq_left atom]
  obtain ⟨m,t⟩ := Classical.choose_spec (max_row H b atom)
  exact ⟨⟨_,m,rfl⟩,t⟩

noncomputable def actual (H : V → V → Rat) (D : Law) (b : Piece E) :=
  Local.pairs (W H) b.ports + (D.N-width b)*largest H b
noncomputable def gap (H : V → V → Rat) (D : Law) (b : Piece E) :=
  if 2 ≤ width b then D.P (width b)-actual H D b else 0

theorem routed_exact (hit : Solves E H) (par : Parameters E vs D) (atom : Atom b)
    (u : Estimate b) :
    routed H vs b ≤ actual H D b + D.q*u.M*Forest.cross vs b := by
  let z := Forest.extras vs b
  let w := fun i j => W H (b.proj i) (b.proj j)
  let y := fun i => z (b.proj i)
  have eq : Local.pairs w b.ports = Local.pairs (W H) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold w
    rw [b.fixes _ hi,b.fixes _ hj]
  have row (i : V) : total b.ports (w i) ≤ largest H b := by
    have e : total b.ports (w i) = total b.ports (W H (b.proj i)) :=
      sum_congr _ (by intro j hj; unfold w; rw [b.fixes j hj])
    rw [e]
    exact (row_info H atom).2 _ (b.port _)
  have nn (i : V) : 0 ≤ y i := by
    let f := fun x => mark (b.proj x) (b.proj i)
    have nonneg (x : V) : 0 ≤ f x := by unfold f mark;grind
    have h := one_member _ nonneg (par.all i)
    have e : f i = 1 := by simp [f,mark]
    change 0 ≤ total vs f - 1
    grind
  have k := local_bound b.ports w y (fun _ => Wdiag H hit _) (fun _ _ => Wsym H _ _) nn
    (Rat.le_refl (a:=Local.pairs w b.ports)) row
    (fun i j => entry_bound H u hit (b.port i) (b.port j))
  have c : routed H vs b = Local.pairs (fun i j => (1+y i)*(1+y j)*w i j) b.ports := by
    apply pair_eq_on
    intro i hi j hj
    unfold y w z Forest.extras
    rw [b.fixes i hi,b.fixes j hj]
    grind
  have cross : Local.pairs (fun i j => y i*y j) b.ports = Forest.cross vs b := by
    apply pair_eq_on
    intro i hi j hj
    unfold y
    rw [b.fixes i hi,b.fixes j hj]
  have e : total b.ports y = total b.ports z :=
    sum_congr _ (by intro i hi; unfold y; rw [b.fixes i hi])
  have total_z : total b.ports z = D.N-width b := by
    rw [Forest.sum_extras,Forest.outside,par.vertices,width]; grind
  rw [← c,cross,e,total_z,eq,← par.edges] at k
  unfold actual
  grind

structure Ledger (H : V → V → Rat) (D : Law) (vs : List V)
    (bs : List (Piece E)) (a : Entry) : Prop where
  sound : ∀ b ∈ bs, Sound b
  size : total bs width = a.size
  ranks : total bs rank = rankSum a.log
  estimate : total bs (routed H vs) + total bs (gap H D) ≤ a.cost + debt a.log

theorem empty : Ledger (E:=E) H D vs [] zero := by
  refine ⟨by simp,rfl,rfl,Rat.le_refl⟩

theorem fork (l : Ledger H D vs bs a) (r : Ledger H D vs cs j) :
    Ledger H D vs (bs++cs) (join a j) := by
  refine ⟨fun b h => (List.mem_append.mp h).elim (l.sound b) (r.sound b),?_,?_,?_⟩
  · rw [sum_append',l.size,r.size];rfl
  · rw [sum_append',l.ranks,r.ranks,join,append_rank]
  · rw [sum_append',sum_append',join,append_debt]
    have := l.estimate
    have := r.estimate
    simp only
    grind

theorem collect (xs : List (Child E)) (ih : ∀ x ∈ xs, Ledger H D vs x.1 x.2) :
    Ledger H D vs (forest xs) (pack (entries xs)) := by
  induction xs with
  | nil => exact empty
  | cons x xs ind =>
    exact fork (ih x List.mem_cons_self) (ind (fun y hy => ih y (by simp [hy])))

theorem ledger (hit : Solves E H) (con : Connected E) (par : Parameters E vs D)
    (tree : Tree D vs bs a) : Ledger H D vs bs a := by
  induction tree with
  | leaf => exact empty
  | fork _ _ _ l r => exact fork l r
  | @bridge bs a i j b old cut fit ih =>
    have w : width b = 1 := by rw [width,cut.ports];simp;grind
    have r : rank b = 0 := by
      rw [rank,w,(two_ports b cut.ports).1,cut.one]; grind
    have z : gap H D b = 0 := by rw [gap,w]; split <;> grind
    refine ⟨?_,?_,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · exact .inl ⟨w,r⟩
      · exact ih.sound d h
    · rw [cons_total,ih.size,w,extend];simp only;grind
    · rw [cons_total,ih.ranks,r,extend];simp only;grind
    · have good := telescope (assemble hit con par old).built
      have h := bridge_bound hit con par cut good.1 good.2.1 fit
      have := ih.estimate
      rw [cons_total,cons_total,z,extend]
      simp only
      grind
  | @block xs b root is children ports same u atom ded large pos cap diam fit ih =>
    have l := collect xs ih
    have oks := children_built (fun c hc => assemble hit con par (children c hc))
    have nn := fun j (hj : j ∈ entries xs) => (telescope (oks j hj)).2.1
    let z := Forest.extras vs b
    obtain ⟨sz,c,_⟩ := weights z same nn
    have tot : total b.ports z = D.N-width b := by
      rw [Forest.sum_extras,Forest.outside,par.vertices,width]; grind
    have up : z root = D.N-width b-(pack (entries xs)).size := by
      rw [ports,cons_total,sz] at tot; grind
    have cross : Forest.cross vs b =
        (D.N-width b-(pack (entries xs)).size)*(pack (entries xs)).size+Blocks.pairs (entries xs) := by
      change Local.pairs (fun i j => z i*z j) b.ports = _
      rw [ports,Local.pairs,total_scalar is (z root) z,up,sz,c]
    refine ⟨?_,?_,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · exact .inr ⟨atom,large,pos,cap,u,ded,diam⟩
      · exact l.sound d h
    · rw [cons_total,l.size];rfl
    · rw [cons_total,l.ranks];rfl
    · have bound := routed_exact hit par atom u
      rw [cross] at bound
      have := l.estimate
      rw [cons_total,cons_total,gap,ite_eq_left large]
      simp only [nonbridge,debt]
      grind

theorem Sound.count (h : Sound b) : 1 ≤ width b ∧ 0 ≤ rank b ∧ rank b ≤ choose (width b) := by
  rcases h with ⟨w,r⟩|⟨_,w,r,c,_⟩
  · rw [w,r,choose]; grind
  · grind

theorem aggregate (bs : List (Piece E)) (h : ∀ b ∈ bs, Sound b) :
    0 ≤ total bs width ∧ 0 ≤ total bs rank ∧ total bs rank ≤ choose (total bs width) := by
  induction bs with
  | nil => simp [total,choose] <;> grind
  | cons b bs ih =>
    obtain ⟨a,c,d⟩ := ih (fun p hp => h p (by simp [hp]))
    obtain ⟨u,v,m⟩ := (h b List.mem_cons_self).count
    rw [cons_total,cons_total]
    exact ⟨by grind,by grind,combine (by grind) a m d⟩

theorem rest (sound : ∀ b ∈ bs, Sound b) (mem : b ∈ bs) :
    width b ≤ total bs width ∧ rank b ≤ total bs rank ∧
      total bs rank-rank b ≤ choose (total bs width-width b) := by
  obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp mem
  have sub : xs++ys ⊆ bs := by rw [e]; intro p hp; grind
  obtain ⟨sw,sr,h⟩ := aggregate (xs++ys) (fun p hp => sound p (sub hp))
  rw [sum_append'] at sw sr
  rw [sum_append',sum_append'] at h
  rw [e,sum_append',sum_append',cons_total,cons_total]
  rw [show total xs width + (width b+total ys width)-width b =
    total xs width + total ys width by grind]
  grind

theorem witness {HT L R : Rat} (bs : List (Piece E)) (sound : ∀ b ∈ bs, Sound b)
    (G : Piece E → Rat) (zero : ∀ b ∈ bs, width b = 1 → G b = 0)
    (eq : total bs rank = L) (pos : 0 < L) (budget : HT + total bs G ≤ R) :
    ∃ b ∈ bs, Data b ∧ rank b*HT ≤ rank b*R - L*G b := by
  apply Classical.byContradiction
  intro no
  let f := fun b => L*G b-rank b*(R-HT)
  have h (b : Piece E) (hb : b ∈ bs) : 0 ≤ f b ∧ (f b = 0 → rank b = 0) := by
    rcases sound b hb with ⟨w,r⟩|data
    · unfold f; rw [zero _ hb w,r];grind
    · have bad : ¬(rank b*HT ≤ rank b*R-L*G b) := fun e => no ⟨b,hb,data,e⟩
      unfold f; grind
  obtain ⟨nn,all⟩ := sum_ge bs f (fun b hb => (h b hb).1)
  have z : total bs f = L*total bs G - (R-HT)*L := by
    have id : f = (fun b => L*G b-(R-HT)*rank b) := by funext b; unfold f; grind
    rw [id,sum_sub bs (fun b => L*G b) (fun b => (R-HT)*rank b),
      total_scalar _ _ G,total_scalar _ _ rank,eq]
  have := Rat.mul_le_mul_of_nonneg_left budget (Rat.le_of_lt pos)
  have force := all (by grind)
  have rank0 : total bs rank = 0 := by
    rw [← sum_zero bs]
    exact sum_congr _ (fun b hb => (h b hb).2 (force b hb))
  grind

theorem choose_actual (hit : Solves E H) (con : Connected E) (par : Parameters E vs D)
    (tr : Tree D vs bs a) (cov : Covers bs) (size : a.size = D.N)
    (cyclic : D.N < (E.length:Rat)) :
    let L := (E.length:Rat)-D.N
    let HT := Local.pairs (W H) vs
    HT + total bs (gap H D) ≤ D.P D.N ∧
    ∃ b ∈ bs, Data b ∧ width b ≤ D.N ∧ rank b ≤ L ∧ L-rank b ≤ choose (D.N-width b) ∧
      rank b*HT ≤ rank b*D.P D.N-L*(D.P (width b)-actual H D b) := by
  have h := ledger hit con par tr
  have cost := (telescope (assemble hit con par tr).built).2.2.2
  rw [size] at cost
  have ranks := h.ranks.trans (block_loss hit con par tr cov size).2
  have budget : Local.pairs (W H) vs + total bs (gap H D) ≤ D.P D.N := by
    have := global_bound H hit con cov vs
    have := h.estimate
    grind
  have pos : 0 < (E.length:Rat)-D.N := by grind
  obtain ⟨b,hb,data,bound⟩ := witness bs h.sound (gap H D)
    (by intro j _ w; rw [gap,w];split <;> grind) ranks pos budget
  rw [gap,ite_eq_left data.2.1] at bound
  have st := rest h.sound hb
  rw [h.size,size,ranks] at st
  exact ⟨budget,b,hb,data,st.1,st.2.1,st.2.2,bound⟩

#print axioms Lollipop.Assembly.Reprice.choose_actual
end Lollipop.Assembly.Reprice
