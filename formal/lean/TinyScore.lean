/-
  Exact rooted costs of a complete or one-edge-deleted core, computed
  by grouping vertices by their incidence with the missing pair and
  the root. No enumeration of graphs or potential values is assumed.
-/
import RankOrdinary
namespace Lollipop.Assembly.Tiny
open Network Local Graph Forest Endpoints
set_option maxHeartbeats 3500000

abbrev Tag := Rat × Rat × Rat

def sample (p c : Rat) (f : Tag → Rat) :=
  (p-3+c)*f (0,0,0)+(1-c)*f (1,0,0)+f (0,1,0)+f (c,0,1)

def σ (x : Tag) := x.1-x.2.1
def η (x : Tag) := x.1+x.2.1

def formula (p t a c : Rat) (x y : Tag) :=
  let d := a*(σ x-σ y)/(p-2)
  let s := 1-σ y*d
  (p-1)*s-a*((2*s+η x-η y)/p)+2*t*((s+x.2.2-y.2.2+c*d)/p)

def score (p t a c γ : Rat) :=
  let H := formula p t a c
  let r := (c,0,1)
  sample p c (fun x => sample p c (W H x)-W H x x)/2 +
    t*sample p c (fun x => (1-x.2.2)*mixed γ H x r)

variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {vs : List V}
    {r u v i j : V} {a : Rat}

def tag (u v r i : V) : Tag := (mark u i,mark v i,mark r i)

structure Setup (b : Piece E) (u v : V) (a : Rat) : Prop where
  hu : u ∈ b.ports
  hv : v ∈ b.ports
  uv : u ≠ v
  status : (a=0 ∧ ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → total E (link b i j)=1) ∨
    (a=1 ∧ Hole b u v)

theorem Setup.remove (d : Setup b u v a) (w : V → V → Rat) (sym : ∀ i j, w i j = w j i) :
    total E (Clip.bill b w) = pairs w b.ports - a*w u v := by
  rcases d.status with ⟨rfl,links⟩|⟨rfl,h⟩
  · unfold Clip.bill
    rw [weighted_edges b w sym,Rat.zero_mul,show ∀ x:Rat,x-0=x by intro; grind]
    apply off_equal _ b.distinct
    intro i hi j hj ne
    rw [links i hi j hj ne,Rat.one_mul]
  · rw [h.remove w sym,Rat.one_mul]

theorem Setup.source (d : Setup b u v a) (con : Connected E) (hi : i ∈ b.ports)
    (hj : j ∈ b.ports) {k : V} (hk : k ∈ b.ports) :
    let φ := voltage con i j
    (b.ports.length : Rat) * φ k - total b.ports φ =
      mark k i - mark k j + (mark u k-mark v k)*(a*(φ u-φ v)) := by
  let φ := voltage con i j
  let w := liftPair (star φ k)
  have sym : ∀ a c, w a c = w c a := by intro a c; unfold w liftPair; grind
  have e := d.remove w sym
  have left : total E (Clip.bill b w) = mark k i - mark k j := by
    have eq : total E (Clip.bill b w) = total E (test φ (pin b k)) :=
      sum_congr E (edge_star b φ k)
    have f : total E (test φ (pin b k)) = pin b k i - pin b k j :=
      voltage_current con i j _
    rw [eq,f]
    unfold pin
    rw [b.fixes i hi,b.fixes j hj]
    unfold mark
    grind
  have full : pairs w b.ports = (b.ports.length : Rat)*φ k-total b.ports φ :=
    total_star _ b.distinct _ _ hk
  rw [left,full] at e
  change (b.ports.length : Rat) * φ k - total b.ports φ =
      mark k i - mark k j + (mark u k-mark v k)*(a*(φ u-φ v))
  unfold w liftPair star at e
  have mu : mark u k=mark k u := by unfold mark;grind
  have mv : mark v k=mark k v := by unfold mark;grind
  grind

private theorem by_div {x y p : Rat} (h : p ≠ 0) (e : x = y*p) : x/p = y := by
  have := Rat.div_mul_cancel (a:=x) h
  grind

theorem Setup.potential (d : Setup b u v a) (con : Connected E) (big : 2 ≤ width b)
    (hi : i ∈ b.ports) (hj : j ∈ b.ports) (ne : i ≠ j)
    (hr : r ∈ b.ports) (rv : r ≠ v) (t : Rat) :
    concentrated con b t r i j =
      formula b.ports.length t a (mark u r) (tag u v r i) (tag u v r j) := by
  let φ := voltage con i j
  let p := (b.ports.length:Rat)
  have pu : p ≠ 0 := by unfold p; unfold width at big; grind
  have pd : p-2 ≠ 0 := by unfold p; unfold width at big; grind
  have eu := d.source con hi hj d.hu
  have ev := d.source con hi hj d.hv
  have ej := d.source con hi hj hj
  have er := d.source con hi hj hr
  dsimp only at eu ev ej er
  have uv := d.uv
  simp only [show mark u u=1 by simp [mark],show mark v v=1 by simp [mark],
    show mark u v=0 by simp [mark,uv],show mark v u=0 by simp [mark,Ne.symm uv]] at eu ev
  rw [voltage_zero,show mark j i=0 by simp [mark,Ne.symm ne],show mark j j=1 by simp [mark]] at ej
  rw [show mark v r=0 by simp [mark,Ne.symm rv]] at er
  have w : core con b i j = (p-1)*total b.ports φ-a*(φ u+φ v) := by
    let f := fun k l => φ k+φ l
    have eq : core con b i j = total E (Clip.bill b f) := by
      apply sum_congr
      intro e _
      unfold Clip.bill f φ weight
      rw [voltage_fixed con hi hj,voltage_fixed con hi hj]
    rw [eq,d.remove f (fun _ _ => Rat.add_comm _ _),pair_linear _ φ]
  have delta : a*(mark u i-mark v i-(mark u j-mark v j))/(p-2) = a*(φ u-φ v) := by
    apply by_div pd
    unfold φ p
    rcases d.status with h|h <;> rw [h.1] at eu ev ⊢ <;> grind
  have s : 1-(mark u j-mark v j)*(a*(φ u-φ v)) = total b.ports φ := by unfold φ;grind
  have c : (2*total b.ports φ+(mark u i+mark v i)-(mark u j+mark v j))/p = φ u+φ v := by
    apply by_div pu
    unfold φ p; grind
  have z : (total b.ports φ+mark r i-mark r j+mark u r*(a*(φ u-φ v)))/p = φ r := by
    apply by_div pu
    unfold φ p; grind
  unfold concentrated
  rw [w]
  dsimp only [formula,tag,σ,η]
  rw [delta,s,c,z]


theorem Setup.sample (d : Setup b u v a) (hr : r ∈ b.ports) (rv : r ≠ v)
    (f : Tag → Rat) :
    total b.ports (fun i => f (tag u v r i)) =
      Tiny.sample b.ports.length (mark u r) f := by
  let c := mark u r
  let q := f (0,0,0)
  let x := (1-c)*(f (1,0,0)-q)
  let y := f (0,1,0)-q
  let z := f (c,0,1)-q
  have exp : total b.ports (fun i => f (tag u v r i)) =
      total b.ports (fun i => q + (x*mark u i+(y*mark v i+z*mark r i))) := by
    apply sum_congr
    intro i _
    have uv := d.uv
    unfold tag x y z q c mark
    grind (splits := 12)
  rw [exp,total_add b.ports (fun _ => q) (fun i => x*mark u i+(y*mark v i+z*mark r i)),
    total_add b.ports (fun i => x*mark u i) (fun i => y*mark v i + z*mark r i),
    total_add b.ports (fun i => y*mark v i) (fun i => z*mark r i),sum_constant,
    total_scalar b.ports x (mark u),total_scalar b.ports y (mark v),total_scalar b.ports z (mark r),
    mark_total _ b.distinct u,mark_total _ b.distinct v,mark_total _ b.distinct r,
    ite_eq_left d.hu,ite_eq_left d.hv,ite_eq_left hr]
  unfold Tiny.sample x y z q c
  grind

theorem Setup.score (d : Setup b u v a) (con : Connected E) (big : 2 ≤ width b)
    (hr : r ∈ b.ports) (rv : r ≠ v) (γ : Rat) (nn : 0 ≤ γ) :
    rootScore con vs b γ r =
      Tiny.score b.ports.length (outside vs b) a (mark u r) γ := by
  let t := outside vs b
  let p := (b.ports.length:Rat)
  let c := mark u r
  let H := concentrated con b t r
  let G := formula p t a c
  let f := tag u v r
  have rr : f r = (c,0,1) := by simp [f,c,tag,mark,Ne.symm rv]
  have point (i : V) (hi : i ∈ b.ports) (j : V) (hj : j ∈ b.ports) (ne : i ≠ j) :
      H i j = G (f i) (f j) := d.potential con big hi hj ne hr rv t
  have diagonal (i : V) : H i i = 0 := by
    have z : voltage con i i = fun _ => 0 := by
      funext x
      have a := voltage_upper con i i x
      have l := nonnegative con (voltage_current con i i) (voltage_zero con i i) x
      rw [resistance_diagonal] at a
      grind
    have q : core con b i i = 0 := by
      unfold core
      rw [← sum_zero E]
      apply sum_congr
      intro e _
      unfold weight
      rw [z];grind
    rw [show H i i = core con b i i + 2*t*voltage con i i r from rfl,q,z]
    grind
  have col : column b γ H r = Tiny.sample p c (fun x => (1-x.2.2)*mixed γ G x (c,0,1)) := by
    rw [← d.sample hr rv]
    apply sum_congr
    intro i hi
    by_cases ne : i=r
    · subst i
      simp only [mixed,diagonal,tag,mark,↓reduceIte]
      rw [Rat.max_def];split <;> grind
    · have z : (f i).2.2 = 0 := by simp [f,tag,mark,Ne.symm ne]
      change mixed γ H i r = (1-(f i).2.2)*mixed γ G (f i) (c,0,1)
      rw [z,← rr,mixed,mixed,point i hi r hr ne,point r hr i hi (Ne.symm ne)]
      grind
  have inner : 2*pairs (W H) b.ports =
      Tiny.sample p c (fun x => Tiny.sample p c (W G x)-W G x x) := by
    have e := double_sum b.ports (W H) (by intro i; unfold W; rw [diagonal,Rat.max_def];split <;> grind)
    have id : (fun i j => W H i j + W H j i) = (fun i j => 2*W H i j) := by
      funext i j
      rw [Wsym H j i]
      grind
    rw [id,pairs_scalar _ 2 (W H)] at e
    rw [← e,← d.sample hr rv]
    apply sum_congr
    intro i hi
    change total b.ports (W H i) = Tiny.sample p c (W G (f i))-W G (f i) (f i)
    rw [← d.sample hr rv]
    have k : total b.ports (W H i) =
        total b.ports (fun j => W G (f i) (f j) - W G (f i) (f i)*mark i j) := by
      apply sum_congr
      intro j hj
      by_cases ne : i=j
      · subst j
        simp only [mark,↓reduceIte,W,diagonal]
        rw [Rat.max_def];split <;> grind
      · rw [show mark i j = 0 by simp [mark,ne],W,point i hi j hj ne,point j hj i hi (Ne.symm ne)]
        unfold W;grind
    rw [k,sum_sub b.ports (fun j => W G (f i) (f j)) (fun j => W G (f i) (f i)*mark i j),
       total_scalar _ _ (mark i),mark_total _ b.distinct i,ite_eq_left hi,Rat.mul_one]
  change pairs (W H) b.ports + t * column b γ H r = _
  rw [col]
  change _ = Tiny.sample p c (fun x => Tiny.sample p c (W G x)-W G x x)/2 + _
  rw [← inner]
  grind

#print axioms Setup.score
end Lollipop.Assembly.Tiny
