import HitCert
import AssemblyTransfer
import SparsePool
namespace Lollipop.SparseCore
open Census Assembly Network Graph Local Assembly.Forest
set_option maxHeartbeats 2500000
variable {V : Type} [DecidableEq V] {A : V → V → Bool} {vs ys : List V}
    {b : Piece (edges A vs)} {r : V} {t z d : Nat}

def checkStep (t d : Nat) (line : List Nat) :
    Adj → List Bool → List Bool → List Nat → Bool
  | a::m,b::bs,c::cs,x::xs =>
    (if b then x == 0 else left x a == right d a line + (if c then 2*t*d else 0)) &&
      checkStep t d line m bs cs xs
  | [],[],[],[] => true
  | _,_,_,_ => false

def select {α : Type} (x : α) : List Bool → List α → α
  | b::bs,y::ys => if b then y else select x bs ys
  | _,_ => x

def both (q : List Bool) : List Nat → Mat Nat → Nat
  | x::xs,r::rs => max x (select 0 q r) + both q xs rs
  | _,_ => 0

abbrev RootCode := Nat × Mat Nat

def verifyRoot (m : Adj) (t z : Nat) (q : List Bool) (code : RootCode) : Bool :=
  let d := code.1
  let u := code.2
  0 < d && shape m.length u &&
    each (fun row line => checkStep t d line m row q line) (eye m.length) u &&
    6*(points m.length u + t*both q (select [] q u) u) < z*d

def testGraph (t z : Nat) (m : Adj) (codes : List RootCode) : Bool :=
  !m.all (fun r => decide (2 ≤ r.count true)) || each (verifyRoot m t z) (eye m.length) codes

def testFamily (N h a z : Nat) (codes : List (List RootCode)) : Bool :=
  each (testGraph (N-h) z) (pool (h+1) a) codes

theorem at_vertex {α β : Type} {P : α → β → Bool} {xs : List α} {cs : List β}
    (e : each P xs cs = true) {x : α} (hx : x ∈ xs) : ∃ c, P x c = true := by
  induction xs generalizing cs with
  | nil => contradiction
  | cons a xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [each,Bool.and_eq_true] at e
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨c,e.1⟩
      exact ih e.2 h

theorem step_point {j : V} {f : V → Nat} {line : List Nat}
    (e : checkStep t d line (tab A ys) (ys.map (fun i => decide (j=i)))
      (ys.map (fun i => decide (r=i))) (ys.map f) = true) :
    ∀ i ∈ ys, (if j=i then f i = 0 else left (f i) (ys.map (A i)) =
      right d (ys.map (A i)) line + (if r=i then 2*t*d else 0)) := by
  suffices aux : ∀ xs : List V,
      checkStep t d line (xs.map (fun i => ys.map (A i))) (xs.map (fun i => decide (j=i)))
        (xs.map (fun i => decide (r=i))) (xs.map f) = true →
      ∀ i ∈ xs, (if j=i then f i = 0 else left (f i) (ys.map (A i)) =
        right d (ys.map (A i)) line + (if r=i then 2*t*d else 0)) from aux ys e
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,checkStep,Bool.and_eq_true,decide_eq_true_eq]
    intro k i hi
    rcases List.mem_cons.mp hi with rfl|h
    · split at k <;> simp_all only [↓reduceIte,beq_iff_eq] <;> grind
    exact ih k.2 _ h

theorem sel {α : Type} (x : α) (f : V → α) (hr : r ∈ ys) :
    select x (ys.map (fun i => decide (r=i))) (ys.map f) = f r := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,select,decide_eq_true_eq]
    split
    · grind
    next h => exact ih ((List.mem_cons.mp hr).resolve_left h)

theorem col_sum (F : V → V → Nat) (T : V → V → Rat) (hr : r ∈ ys)
    {den : Rat} (hd : 0<den) (eq : ∀ i j, T i j * den = F j i) :
    total ys (cost T r) * den =
    (both (ys.map (fun i => decide (r=i))) (select [] (ys.map (fun i => decide (r=i))) (tab F ys))
      (tab F ys) : Rat) := by
  unfold tab
  rw [sel _ (fun i => ys.map (F i)) hr]
  suffices aux : ∀ xs : List V, total xs (cost T r)*den =
      (both (ys.map (fun i => decide (r=i))) (xs.map (F r)) (xs.map (fun i => ys.map (F i))) : Rat)
      from aux ys
  intro xs
  induction xs with
  | nil => simp [total,both] <;> grind
  | cons i xs ih =>
    rw [cons_total,Rat.add_mul,ih,List.map_cons,List.map_cons,both,sel _ (F i) hr,Rat.natCast_add]
    have u := scaled_max hd (eq i r) (eq r i)
    unfold cost
    rw [← u,Rat.max_def,Rat.max_def]
    split <;> split <;> grind

omit [DecidableEq V] in
theorem realize_on {m : Mat Nat} (nd : ys.Nodup) (hm : shape ys.length m = true) :
    ∃ f : V → V → Nat, tab f ys = m := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨rows,he⟩ := realize nd (eq_of_beq h : m.length=ys.length)
  have ex (i : V) (hi : i ∈ ys) : ∃ f : V → Nat, ys.map f = rows i := by
    apply realize nd
    apply eq_of_beq
    apply List.all_eq_true.mp k
    rw [← he]
    exact List.mem_map.mpr ⟨_,hi,rfl⟩
  classical
  let f := fun i => if hi : i ∈ ys then Classical.choose (ex i hi) else fun _ => 0
  refine ⟨f,?_⟩
  rw [tab,← he]
  apply List.map_congr_left
  intro i hi
  unfold f
  rw [dite_eq_left hi]
  exact Classical.choose_spec (ex i hi)

end Lollipop.SparseCore
