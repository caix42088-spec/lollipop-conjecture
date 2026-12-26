import RootGrid
import Concentrated
import SparseCore
namespace Lollipop.SparseCore
open Census Assembly Network Graph Local Assembly.Forest
set_option maxHeartbeats 2500000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs ys : List V}
    {b : Piece (edges A vs)} {r : V} {t z d : Nat}

theorem valid_root (g : Valid A vs) (perm : ys.Perm b.ports) (hr : r ∈ ys)
    {code : RootCode}
    (ok : verifyRoot (tab A ys) t z (ys.map (fun i => decide (r=i))) code = true)
    (ext : outside vs b = (t:Rat)) {γ : Rat} (nn : 0 ≤ γ) :
    6*rootScore g.con vs b γ r < (z:Rat) := by
  rcases code with ⟨den,u⟩
  have nd := perm.nodup_iff.mpr b.distinct
  have tl : (tab A ys).length = ys.length := by simp [tab]
  simp only [verifyRoot,Bool.and_eq_true,decide_eq_true_eq,tl] at ok
  obtain ⟨⟨⟨dp,sh⟩,steps⟩,score⟩ := ok
  have hd : 0 < (den:Rat) := Rat.natCast_pos.mpr dp
  obtain ⟨F,rfl⟩ := realize_on nd sh
  rw [eye_ok nd] at steps
  let T i j := (F j i:Rat)/den
  have scale (i j) : T i j * den = F j i := Rat.div_mul_cancel (by grind)
  have same (i : V) (hi : i ∈ b.ports) (j : V) (hj : j ∈ b.ports) :
      concentrated g.con b t r i j = T i j := by
    have k := each_ok steps j (perm.mem_iff.mpr hj)
    have e := step_point (r:=r) (j:=j) (A:=A) (ys:=ys) (f:=F j) k
    refine exact_concentrated g b perm (perm.mem_iff.mp hr) hj t (fun x => T x j) ?_ ?_ i hi
    · have c := e j (perm.mem_iff.mpr hj)
      rw [ite_eq_left rfl] at c
      have q := scale j j
      rw [c] at q
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hd <;> grind
    intro x hx ne
    have p := e x hx
    rw [ite_eq_right ne.symm] at p
    have l := lhs ys (A x) (F j x) den hd
    have q := rhs ys (A x) (F j) den hd
    rw [p,Rat.natCast_add] at l
    unfold T
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hd <;>
      rw [Rat.add_mul,q,l] <;> split <;> split <;> grind
  have eq : pairs (W (concentrated g.con b t r)) b.ports = pairs (cost T) ys := by
    rw [cost_perm perm]
    apply pair_eq_on
    intro i hi j hj
    unfold W cost
    rw [same i hi j hj,same j hj i hi]
  have le : column b γ (concentrated g.con b t r) r ≤ total ys (cost T r) := by
    rw [column,total_perm perm]
    apply sum_le_on
    intro i hi
    have hr' := perm.mem_iff.mp hr
    unfold mixed cost
    rw [same i hi r hr',same r hr' i hi,Rat.max_def,Rat.max_def]
    split <;> split <;> grind
  have upper := Rat.mul_le_mul_of_nonneg_left le (show 0 ≤ (t:Rat) from Rat.natCast_nonneg)
  have a := points_ok F T ys hd scale
  have l := col_sum F T hr hd scale
  have q := Rat.natCast_lt_natCast.mpr score
  simp only [Rat.natCast_mul,Rat.natCast_add] at q
  rw [← a,← l] at q
  unfold rootScore
  dsimp only
  rw [ext,eq]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  have := Rat.mul_le_mul_of_nonneg_right upper (Rat.le_of_lt hd)
  grind

theorem sound (g : Valid A vs) (atom : Atom b) (large : 2 ≤ width b)
    (hr : r ∈ b.ports) {N h a : Nat} (sz : b.ports.length=h+1)
    (ext : outside vs b = ((N-h:Nat):Rat)) (miss : missing b=(a:Rat))
    (lo : 2 ≤ a) (hi : a ≤ 5) (pass : Verified N h a) :
    let m := (N:Rat)+Assembly.choose h-a
    outwardP N m (outside vs b) + rootScore g.con vs b (reserve m (outside vs b)) r <
      (Short.target N).value := by
  obtain ⟨z,⟨hl,hu,_,nn,bill⟩,codes,test⟩ := pass
  have f := missing_sum g b
  obtain ⟨ys,p,k⟩ := cover b.ports A g.sym g.diag b.distinct (by omega) (by omega) lo hi
    (by grind)
  rw [sz] at k
  obtain ⟨cs,cert⟩ := at_vertex test k
  have two : (tab A ys).all (fun v => decide (2 ≤ v.count true))=true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact decide_eq_true (two_neighbors g b atom large p.symm i hi)
  rw [testGraph,two,show (tab A ys).length=ys.length by simp [tab],eye_ok (p.nodup_iff.mp b.distinct)] at cert
  simp only [Bool.not_true,Bool.false_or] at cert
  have mem : ys.map (fun i => decide (r=i)) ∈ tab (fun i j => decide (i=j)) ys :=
    List.mem_map.mpr ⟨r,p.mem_iff.mp hr,rfl⟩
  obtain ⟨code,ok⟩ := at_vertex cert mem
  have bound := valid_root g p.symm (p.mem_iff.mp hr) ok ext nn
  dsimp only
  rw [ext]
  grind

#print axioms sound
end Lollipop.SparseCore
