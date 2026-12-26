/-
  From arbitrary walks in a connected graph to single edge-disjoint
  routes, then to the global quadratic upper bound of Section 2.
-/
import Score
namespace Lollipop.Network
open Local
set_option maxHeartbeats 2400000
variable {V : Type}

theorem trim_walk {u v x : V} {P : List (Edge V)} (path : Walk u v P)
    (e : Edge V) (mem : e ∈ P) (hx : x = e.1 ∨ x = e.2) :
    ∃ Q, Walk x v Q ∧ Q.Sublist P := by
  induction path with
  | stop => simp at mem
  | @next u w v P h ih =>
    rcases List.mem_cons.mp mem with eq|hm
    · subst e
      rcases hx with a|a
      · exact ⟨_,a.symm ▸ (Walk.next (u := u) h), .refl _⟩
      · exact ⟨_,a.symm ▸ h, .cons _ (.refl _)⟩
    · obtain ⟨Q,q,s⟩ := ih hm
      exact ⟨Q,q,.cons _ s⟩
  | @back u w v P h ih =>
    rcases List.mem_cons.mp mem with eq|hm
    · subst e
      rcases hx with a|a
      · exact ⟨_,a.symm ▸ h,.cons _ (.refl _)⟩
      · exact ⟨_,a.symm ▸ (Walk.back (u := u) h), .refl _⟩
    · obtain ⟨Q,q,s⟩ := ih hm
      exact ⟨Q,q,.cons _ s⟩

theorem walk_trail {u v : V} {P : List (Edge V)} (path : Walk u v P) :
    ∃ Q, Walk u v Q ∧ Q.Sublist P ∧ Q.Nodup := by
  induction path with
  | stop => exact ⟨[],.stop _,.refl _,by simp⟩
  | @next u w v P h ih =>
    obtain ⟨Q,q,s,nd⟩ := ih
    by_cases mem : (u,w) ∈ Q
    · obtain ⟨R,r,t⟩ := trim_walk q (u,w) mem (Or.inl (rfl : u = u))
      exact ⟨R,r,.cons _ (t.trans s),nd.sublist t⟩
    · exact ⟨_,.next q,.cons_cons _ s,List.nodup_cons.mpr ⟨mem,nd⟩⟩
  | @back u w v P h ih =>
    obtain ⟨Q,q,s,nd⟩ := ih
    by_cases mem : (w,u) ∈ Q
    · obtain ⟨R,r,t⟩ := trim_walk q (w,u) mem (Or.inr (rfl : u = u))
      exact ⟨R,r,.cons _ (t.trans s),nd.sublist t⟩
    · exact ⟨_,.back q,.cons_cons _ s,List.nodup_cons.mpr ⟨mem,nd⟩⟩

theorem split_sublist {P E : List V} (nd : P.Nodup) (inc : ∀ e ∈ P, e ∈ E) :
    ∃ D, E.Perm (P ++ D) := by
  classical
  induction P generalizing E with
  | nil => exact ⟨E,.refl _⟩
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem := inc x List.mem_cons_self
    have sub : ∀ y ∈ xs, y ∈ E.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (inc _ (List.mem_cons_of_mem _ hy))
    obtain ⟨D,p⟩ := ih rest sub
    exact ⟨D, (List.perm_cons_erase mem).trans (.cons x p)⟩

theorem Connected.route {E : List (Edge V)} (con : Connected E) (u v : V) :
    Routes u v 1 E := by
  obtain ⟨P,path,inc⟩ := con u v
  obtain ⟨Q,q,s,nd⟩ := walk_trail path
  obtain ⟨D,perm⟩ := split_sublist (E := E) nd (fun e he => inc e (s.subset he))
  exact .add q (.unused D) perm

def pairCount (l : Rat) : Rat := l * (l-1) / 2

theorem twice_count (l : Rat) : 2 * pairCount l = l*(l-1) := by
  unfold pairCount
  rw [Rat.mul_comm 2, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)]

theorem total_const (xs : List V) (c : Rat) :
    total xs (fun _ => c) = (xs.length : Rat)*c := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => rw [cons_total,ih,List.length_cons]; grind

theorem pairs_const (xs : List V) (c : Rat) :
    pairs (fun _ _ => c) xs = pairCount (xs.length : Rat)*c := by
  induction xs with
  | nil =>
    have := twice_count 0
    simp [pairs] <;> grind
  | cons x xs ih =>
    rw [pairs, total_const, ih,List.length_cons]
    have := twice_count (xs.length : Rat)
    have h := twice_count ((xs.length+1 : Nat) : Rat)
    grind

variable {A : V → V → Bool} {xs : List V}

noncomputable def kirchhoff (g : Census.Valid A xs) :=
  pairs (resistance g.con) xs

/-- The family of supporting lines at arbitrary resistance a. -/
theorem ht_linear (g : Census.Valid A xs) (a : Rat) :
    Census.HT g ≤ (2 * ((Graph.edges A xs).length : Rat) - 2*a) * kirchhoff g +
      pairCount xs.length * a^2 := by
  let b := 2 * ((Graph.edges A xs).length : Rat) - 2*a
  have bound : ∀ i j, Census.cost (Census.time g) i j ≤
      b * resistance g.con i j + a^2 := by
    intro i j
    have f := max_bound_canonical g.con (g.con.route i j)
    change max (hittingTime g.con i j) (hittingTime g.con j i) ≤ _
    have s := square (resistance g.con i j - a)
    unfold b
    grind
  have h := pairs_mono xs bound
  rw [pairs_add xs (fun i j => b * resistance g.con i j) (fun _ _ => a^2),
    pairs_scalar xs b (resistance g.con), pairs_const] at h
  exact h

theorem ht_quadratic (g : Census.Valid A xs) (hn : 2 ≤ xs.length) :
    Census.HT g ≤ 2 * ((Graph.edges A xs).length : Rat) * kirchhoff g -
      kirchhoff g ^ 2 / pairCount xs.length := by
  let c := pairCount (xs.length : Rat)
  have h : 1 < (xs.length : Rat) := by
    have e := Rat.intCast_lt_intCast.mpr (show (1 : Int) < xs.length by omega)
    simpa only [Rat.intCast_natCast,Rat.intCast_ofNat] using e
  have cp : 0 < c := by
    have e := Rat.mul_pos (show 0 < (xs.length : Rat) by grind)
      (show 0 < (xs.length : Rat) - 1 by grind)
    have q := twice_count (xs.length : Rat)
    unfold c
    grind
  have cn : c ≠ 0 := by grind
  have b := ht_linear g (kirchhoff g / c)
  have d := Rat.div_mul_cancel (a := kirchhoff g) cn
  have s := Rat.div_mul_cancel (a := kirchhoff g ^ 2) cn
  change Census.HT g ≤ (2 * ((Graph.edges A xs).length : Rat) -
    2 * (kirchhoff g / c)) * kirchhoff g + c * (kirchhoff g / c)^2 at b
  apply Rat.le_of_mul_le_mul_right _ cp
  have f := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt cp)
  change Census.HT g * c ≤ (2 * ((Graph.edges A xs).length : Rat) * kirchhoff g -
      kirchhoff g ^ 2 / c) * c
  grind

#print axioms Connected.route
#print axioms ht_linear
#print axioms ht_quadratic
end Lollipop.Network

