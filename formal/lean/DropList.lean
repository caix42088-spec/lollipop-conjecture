import RecCut
namespace Lollipop.RecSpec.Drop
open Network Assembly Local
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {E F : List (Edge V)} {b : Piece E} {v r : V}

theorem filtered {T : Type} (xs : List T) (p : T → Bool) (f : T → Rat) :
    total (xs.filter p) f = total xs (fun i => if p i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i <;> simp only [List.filter_cons,h, Bool.false_eq_true,↓reduceIte,cons_total,ih] <;> grind

def near (_b : Piece E) (v i : V) := decide (v ≠ i ∧ ((v,i) ∈ E ∨ (i,v) ∈ E))
def W (b : Piece E) (v : V) := b.ports.filter (near b v)

theorem near_eq (simple : Simple E) (hv : v ∈ b.ports) {i : V} (hi : i ∈ b.ports) (ne : v ≠ i) :
    total E (link b v i) = if near b v i then 1 else 0 := by
  have fv := b.fixes _ hv
  have fi := b.fixes _ hi
  have nn (e : Edge V) : 0 ≤ link b v i e := by
    unfold link pin mark
    split <;> split <;> split <;> split <;> grind
  simp only [near,decide_eq_true_eq]
  split
  · next a =>
    apply Rat.le_antisymm (projected_simple simple b ne)
    rcases a.2 with h|h
    · have t := one_member E nn h
      simpa [link,pin,mark,fv,fi,ne,Ne.symm ne,Rat.add_zero,Rat.zero_add] using t
    · have t := one_member E nn h
      simpa [link,pin,mark,fv,fi,ne,Ne.symm ne,Rat.add_zero,Rat.zero_add] using t
  · next a =>
    rw [← sum_zero E]
    apply sum_congr
    intro e he
    have x : ¬(e.1=v ∧ e.2=i) := by rintro ⟨l,k⟩; apply a; refine ⟨ne, .inl ?_⟩;rw [← l,← k]; exact he
    have y : ¬(e.1=i ∧ e.2=v) := by rintro ⟨l,k⟩; apply a; refine ⟨ne, .inr ?_⟩;rw [← l,← k]; exact he
    unfold link pin mark
    rcases b.retract e he with h|⟨l,k⟩ <;> grind

def star (b : Piece E) (v : V) (f : V → Rat) (e : Edge V) :=
  if b.proj e.1 = v then (if b.proj e.2 = v then 0 else f (b.proj e.2))
  else (if b.proj e.2 = v then f (b.proj e.1) else 0)

theorem star_sum (simple : Simple E) (hv : v ∈ b.ports) (f : V → Rat) :
    total (W b v) f = total E (star b v f) := by
  let g i := if v = i then 0 else f i
  have eq : total (W b v) f = total b.ports (fun i => total E (fun e => g i * link b v i e)) := by
    rw [W,filtered]
    apply sum_congr
    intro i hi
    rw [total_scalar E (g i) (link b v i)]
    by_cases ne : v = i
    · simp [g,ne,near]
    rw [near_eq simple hv hi ne]
    unfold g
    split <;> grind
  rw [eq,sum_swap b.ports E (fun i e => g i * link b v i e)]
  apply sum_congr
  intro e he
  let a := b.proj e.1
  let c := b.proj e.2
  have eq' (i : V) : g i * link b v i e =
      mark a i * (mark c v * g i) + mark c i * (mark a v * g i) := by
    unfold link pin a c
    grind
  rw [sum_congr _ (fun i _ => eq' i),total_add _ (fun i => mark a i * (mark c v * g i))
    (fun i => mark c i * (mark a v * g i)),mark_sum _ b.distinct a (fun i => mark c v * g i),
    mark_sum _ b.distinct c (fun i => mark a v * g i),ite_eq_left (b.port _),ite_eq_left (b.port _)]
  unfold a c g star mark
  grind

theorem degree (simple : Simple E) (hv : v ∈ b.ports) :
    ((W b v).length:Rat) = internalDegree b v := by
  have q := star_sum simple hv (fun _ => 1)
  rw [sum_constant,Rat.mul_one] at q
  rw [q]
  apply sum_congr
  intro e he
  unfold star pin mark
  grind

theorem subW : W b v ⊆ b.ports.erase v := by
  intro i hi
  simp [W,near] at hi
  exact (List.mem_erase_of_ne (Ne.symm hi.2.1)).mpr hi.1

theorem edgesW (con : Connected E) (b : Piece E) (v : V) (i : V) (hi : i ∈ W b v) :
    resistance con v i ≤ 1 := by
  simp [W,near] at hi
  rcases hi.2.2 with l|l
  · exact resistance_edge con l
  rw [resistance_symm]
  exact resistance_edge con l

end Lollipop.RecSpec.Drop
