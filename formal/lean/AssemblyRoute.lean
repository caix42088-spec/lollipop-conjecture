/-
  Recover the gamma-reserve version of (VI) on all unordered pairs.
  Each mixed pair spends its own reserve on a possible reversal of
  the piece direction. The reserve is not charged to outer pairs.
-/
import AssemblyTransfer
namespace Lollipop.Assembly.Forest
open Network Local
set_option maxHeartbeats 2900000
variable {V : Type} [DecidableEq V] {E : List (Edge V)} {b : Piece E} {vs : List V}

theorem port_sum (nd : vs.Nodup) (full : ∀ i, i ∈ vs) (b : Piece E) (f : V → Rat) :
    total vs (fun i => if i ∈ b.ports then f i else 0) = total b.ports f := by
  have eq : total vs (fun i => if i ∈ b.ports then f i else 0) =
      total vs (fun i => total b.ports (fun j => mark i j*f j)) := by
    apply sum_congr
    intro i _
    exact (mark_sum _ b.distinct i f).symm
  rw [eq, sum_swap vs b.ports (fun i j => mark i j*f j)]
  apply sum_congr
  intro j _
  have e : (fun i => mark i j*f j) = (fun i => mark j i*f j) := by
    funext i
    unfold mark
    split <;> split <;> grind
  rw [e, mark_sum _ nd j (fun _ => f j), ite_eq_left (full j)]

theorem outer_sum (nd : vs.Nodup) (full : ∀ i, i ∈ vs) (b : Piece E) (f : V → Rat) :
    total vs (fun i => if i ∈ b.ports then 0 else f (b.proj i)) =
      total b.ports (fun i => extras vs b i * f i) := by
  have eq : total vs (fun i => if i ∈ b.ports then 0 else f (b.proj i)) =
      total vs (fun i => f (b.proj i) - (if i ∈ b.ports then f i else 0)) := by
    apply sum_congr
    intro i _
    split
    next hi => rw [b.fixes _ hi]; grind
    · grind
  rw [eq,sum_sub vs (fun i => f (b.proj i)) (fun i => if i ∈ b.ports then f i else 0),
    group_sum vs b f,port_sum nd full b f,← sum_sub]
  apply sum_congr
  intro i _
  unfold extras
  grind

def diff (H : V → V → Rat) (γ : Rat) (b : Piece E) (i j : V) : Rat :=
  if j ∈ b.ports then 0 else if i ∈ b.ports then
    mixed 0 H i (b.proj j) - mixed γ H i (b.proj j) else 0

theorem correction_sum (con : Connected E) (nd : vs.Nodup) (full : ∀ i, i ∈ vs)
    (b : Piece E) (γ : Rat) :
    pairs (fun x y => diff (hittingTime con) γ b x y +
      diff (hittingTime con) γ b y x) vs = linear con vs b 0 - linear con vs b γ := by
  let H := hittingTime con
  let f := diff H γ b
  let F := fun j => column b 0 H j - column b γ H j
  have diag : ∀ i, f i i = 0 := by intro i; unfold f diff; split <;> simp_all
  change pairs (fun x y => f x y + f y x) vs = _
  rw [← double_sum vs f diag, sum_swap vs vs f]
  have eq : total vs (fun j => total vs (fun i => f i j)) =
      total vs (fun j => if j ∈ b.ports then 0 else F (b.proj j)) := by
    apply sum_congr
    intro j _
    unfold f diff
    by_cases h : j ∈ b.ports
    · simp only [h,↓reduceIte,sum_zero]
    · simp only [h,↓reduceIte]
      rw [port_sum nd full b (fun i => mixed 0 H i (b.proj j) - mixed γ H i (b.proj j)),
        sum_sub b.ports (fun i => mixed 0 H i (b.proj j)) (fun i => mixed γ H i (b.proj j))]
      rfl
  rw [eq,outer_sum nd full b F]
  unfold linear
  rw [← sum_sub]
  apply sum_congr
  intro i _
  unfold F H
  grind

def bridgeTime (H : V → V → Rat) (bs : List (Piece E)) (x y : V) :=
  total bs (fun p => H (p.proj x) (p.proj y))

def bridgeCost (H : V → V → Rat) (bs : List (Piece E)) (x y : V) :=
  total bs (fun p => W H (p.proj x) (p.proj y))

omit [DecidableEq V] in
theorem bridge_le (H : V → V → Rat) (bs : List (Piece E)) (x y : V) :
    bridgeTime H bs x y ≤ bridgeCost H bs x y ∧
    bridgeTime H bs y x ≤ bridgeCost H bs x y := by
  constructor <;> apply total_mono <;> intro p <;> unfold W <;> rw [Rat.max_def] <;>
    split <;> grind

def Advantage (H : V → V → Rat) (bs : List (Piece E)) (b : Piece E) (γ : Rat) :=
  γ = 0 ∨ ∀ x ∈ b.ports, ∀ y, y ∉ b.ports →
    γ ≤ bridgeTime H bs x y - bridgeTime H bs y x

omit [DecidableEq V] in
theorem separated {x y a c u v P γ : Rat} (e : x = a+u) (f : y = c+v)
    (hu : u ≤ P) (hv : v ≤ P) (adv : γ = 0 ∨ γ ≤ u-v) :
    max x y ≤ P + max a (c-γ) := by
  rw [Rat.max_def,Rat.max_def]
  split <;> split <;> grind

theorem route_point (con : Connected E) (b : Piece E) (bs : List (Piece E))
    (γ : Rat) (cov : Covers (b::bs)) (advantage : Advantage (hittingTime con) bs b γ)
    (x y : V) :
    let H := hittingTime con
    W H x y ≤ bridgeCost H bs x y + W H (b.proj x) (b.proj y) -
      (diff H γ b x y + diff H γ b y x) := by
  let H := hittingTime con
  have hit : Solves E H := hittingTime_equation con
  have sum (i j : V) : H i j = H (b.proj i) (b.proj j) + bridgeTime H bs i j := by
    have h := segment_sum H hit con cov i j
    rw [cons_total] at h
    exact h
  have a := sum x y
  have c := sum y x
  obtain ⟨l,r⟩ := bridge_le H bs x y
  have plain : W H x y ≤ bridgeCost H bs x y + W H (b.proj x) (b.proj y) := by
    unfold W
    rw [Rat.max_def,Rat.max_def]
    split <;> split <;> grind
  have adv (i j : V) (hi : i ∈ b.ports) (hj : j ∉ b.ports) :
      γ = 0 ∨ γ ≤ bridgeTime H bs i j - bridgeTime H bs j i :=
    advantage.imp (fun h => h) (fun h => h i hi j hj)
  change W H x y ≤ bridgeCost H bs x y + W H (b.proj x) (b.proj y) -
    (diff H γ b x y + diff H γ b y x)
  by_cases hx : x ∈ b.ports
  · by_cases hy : y ∈ b.ports
    · simp only [diff,hx,hy,↓reduceIte]
      grind
    · have h : W H x y ≤ bridgeCost H bs x y + mixed γ H (b.proj x) (b.proj y) :=
        separated a c l r (adv x y hx hy)
      rw [b.fixes x hx] at h ⊢
      simp only [diff,hx,hy,↓reduceIte,zero_mixed]
      grind
  · by_cases hy : y ∈ b.ports
    · have h : W H y x ≤ bridgeCost H bs x y + mixed γ H (b.proj y) (b.proj x) :=
        separated c a r l (adv y x hy hx)
      rw [b.fixes y hy, Wsym H y x] at h
      rw [b.fixes y hy,Wsym H (b.proj x) y]
      simp only [diff,hx,hy,↓reduceIte,zero_mixed]
      grind
    · simp only [diff,hx,hy,↓reduceIte]
      grind

theorem route_bound (con : Connected E) (nd : vs.Nodup) (full : ∀ i, i ∈ vs)
    (b : Piece E) (bs : List (Piece E)) (γ : Rat) (cov : Covers (b::bs))
    (advantage : γ = 0 ∨ ∀ x ∈ b.ports, ∀ y, y ∉ b.ports →
       γ ≤ total bs (fun p => hittingTime con (p.proj x) (p.proj y)) -
         total bs (fun p => hittingTime con (p.proj y) (p.proj x))) :
    pairs (W (hittingTime con)) vs ≤
      total bs (routed (hittingTime con) vs) + charge con vs b γ := by
  let H := hittingTime con
  let w := fun i j => W H (b.proj i) (b.proj j)
  let f := fun i j => diff H γ b i j + diff H γ b j i
  have hit : Solves E H := hittingTime_equation con
  have a : pairs (W H) vs ≤ pairs (fun i j => bridgeCost H bs i j + w i j - f i j) vs :=
    pairs_mono vs (route_point con b bs γ cov advantage)
  have e : pairs (bridgeCost H bs) vs = total bs (routed H vs) := by
    unfold bridgeCost
    rw [pairs_swap vs bs (fun p i j => W H (p.proj i) (p.proj j))]
    exact sum_congr _ (fun p _ => count_routed H hit vs p)
  have q : pairs w vs = charge con vs b 0 :=
    (count_routed H hit vs b).trans (charge_zero con vs b).symm
  have c : pairs f vs = linear con vs b 0 - linear con vs b γ := correction_sum con nd full b γ
  rw [pair_sub _ (fun i j => bridgeCost H bs i j + w i j) f,
    pairs_add _ (bridgeCost H bs) w,e,q,c] at a
  change pairs (W H) vs ≤ total bs (routed H vs) + charge con vs b γ
  unfold charge at *
  grind

theorem combined (con : Connected E) (h : Single vs b)
    (bs : List (Piece E)) (γ : Rat) (cov : Covers (b::bs))
    (advantage : Advantage (hittingTime con) bs b γ) {D M : Rat}
    (row : ∀ j ∈ b.ports, total b.ports (resistance con j) ≤ D)
    (diam : ∀ i ∈ b.ports, ∀ j ∈ b.ports, i ≠ j → resistance con i j ≤ M)
    (positive : 0 < outside vs b) :
    ∃ r ∈ b.ports, (∀ i ∈ b.ports, rootScore con vs b γ i ≤ rootScore con vs b γ r) ∧
      pairs (W (hittingTime con)) vs ≤ total bs (routed (hittingTime con) vs) +
        rootScore con vs b γ r + (2*(E.length : Rat)*M+4*D)*cross vs b := by
  obtain ⟨r,hr,hi,ub⟩ := transfer_bound con h γ row diam positive
  have q := route_bound con h.nd h.full b bs γ cov advantage
  exact ⟨r,hr,hi,by grind⟩

#print axioms correction_sum
#print axioms route_bound
#print axioms combined
end Lollipop.Assembly.Forest

