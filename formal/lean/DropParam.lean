import DropFacts
namespace Lollipop.RecSpec.Drop
open Network Assembly Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E F : List (Edge V)} {b : Piece E} {v r : V}

theorem any_vertex (c : Connected E) (simple : Simple E) (atom : Atom b) (hv : v ∈ b.ports)
    {h A : Nat} (lo : 2 ≤ h) (w : width b=(h:Rat)) (a : missing b=(A:Rat)) :
    let d := (W b v).length
    2 ≤ d ∧ d ≤ h ∧ h-d ≤ A ∧ ∃ r, ∃ hr : r ∈ W b v,
      width (J b v hr)=((h-1:Nat):Rat) ∧ missing (J b v hr)=((A-(h-d):Nat):Rat) ∧
      2*(A-(h-d)) ≤ (h-1)*(h-2) := by
  let d := (W b v).length
  have g : (d:Rat)=internalDegree b v := degree simple hv
  have big : 2 ≤ width b := by rw [w];exact Rat.natCast_le_natCast.mpr lo
  have dl : 2 ≤ d := Rat.natCast_le_natCast.mp (by rw [g];exact two_degree atom big hv)
  have cap : (d:Rat) ≤ width b := by
    rw [← len_eq hv]
    exact Rat.natCast_le_natCast.mpr ((b.distinct.sublist List.filter_sublist).length_le_of_subset
      (subW (b:=b) (v:=v)))
  have du : d≤h := Rat.natCast_le_natCast.mp (by grind)
  have df : h-d ≤ A := by
    have q : width b - missing b ≤ internalDegree b v := deficit_degree simple b hv
    have k : h ≤ A+d := Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add];grind)
    omega
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil (W b v) (by intro e;unfold d at dl;rw [e] at dl;contradiction)
  have e := count simple hv hr
  have l : ((J b v hr).ports.length:Rat)=width b := len_eq hv
  have p := congrArg (fun i : Nat => (i:Rat)) (show h-1+1=h by omega)
  have q := congrArg (fun i : Nat => (i:Rat)) (show A-(h-d)+h=A+d by omega)
  simp only [Rat.natCast_add] at p q
  have j : width (J b v hr)=((h-1:Nat):Rat) := by rw [width,l];grind
  have m : missing (J b v hr)=((A-(h-d):Nat):Rat) := by
    unfold missing rank choose at a ⊢
    rw [width,l] -- width of the retained piece
    change edgeCount (J b v hr)+(d:Rat)=edgeCount b at e
    grind
  obtain ⟨k,i,_,x,y,z⟩ := params (together c atom hv hr) (smaller simple b v r) (J b v hr)
    (by rw [j];exact Rat.natCast_le_natCast.mpr (by omega : 1≤h-1))
  rw [show k=h-1 from Rat.natCast_inj.mp (x.symm.trans j),
    show i=A-(h-d) from Rat.natCast_inj.mp (y.symm.trans m),show h-1-1=h-2 by omega] at z
  exact ⟨dl,du,df,r,hr,j,m,z⟩

theorem deletion (V : Type) [DecidableEq V] (t : Table) : Deletion V t := by
  intro E c simple b h A lo hi pos w a atom ih
  obtain ⟨v,hv,minimal⟩ : ∃ v ∈ b.ports, ∀ x ∈ b.ports, internalDegree b v ≤ internalDegree b x := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil b.ports (by
      have := atom.1;intro e;rw [e] at this;contradiction)
    exact min_on b.ports _ _ hr
  obtain ⟨dl,du,df,r,hr,j,m,z⟩ := any_vertex c simple atom hv lo w a
  have u := ih (together c atom hv hr) (smaller simple b v r) (J b v hr)
    (by omega) (by omega) j m
  have g := degree simple hv
  have low (x) (hx : x ∈ b.ports) : ((W b v).length:Rat) ≤ internalDegree b x := by
    rw [g];exact minimal x hx
  refine ⟨(W b v).length,v,hv,dl,du,df,?_,z,low,bound c simple hv hr _ rfl
    (by rw [w];exact Rat.natCast_pos.mpr (by omega)) (by omega)
    (by rw [w];exact Rat.natCast_le_natCast.mpr du) u⟩
  have l := sum_le_on _ low
  rw [sum_constant,handshaking] at l
  have e : (b.ports.length:Rat) = (h:Rat)+1 := by unfold width at w;grind
  rw [e] at l
  unfold missing choose rank at a
  rw [w] at a
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_add]
  grind

#print axioms deletion
end Lollipop.RecSpec.Drop
