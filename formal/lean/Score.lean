import Census
import First
namespace Lollipop.Census
open Graph Local Network
set_option maxHeartbeats 2000000
variable {V α β γ : Type}

/-- A finite connected undirected simple graph on an arbitrary vertex type. -/
structure Valid (A : V → V → Bool) (xs : List V) : Prop where
  sym : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = false
  nd : xs.Nodup
  full : ∀ i, i ∈ xs
  con : Connected (edges A xs)

variable {A : V → V → Bool} {xs ys : List V}

noncomputable def time (g : Valid A xs) (i j : V) : Rat :=
  Classical.choose (hitting_exists g.con j) i

theorem time_step (g : Valid A xs) (t : V) :
    Step A xs t (fun i => time g i t) :=
  (step_iff g.sym g.diag g.nd g.full).mpr (Classical.choose_spec (hitting_exists g.con t))

theorem total_perm (e : ys.Perm xs) (f : V → Rat) : total ys f = total xs f := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [cons_total,cons_total,ih]
  | swap a b zs => simp only [cons_total]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem exact_time (g : Valid A xs) (e : ys.Perm xs) (t : V) (f : V → Rat)
    (h : Step A ys t f) : ∀ i, time g i t = f i := by
  have s : Step A xs t f := by
    refine ⟨h.1,fun i hi => ?_⟩
    rw [← total_perm e, ← total_perm e]
    exact h.2 i hi
  have id := hitting_unique g.con (Classical.choose_spec (hitting_exists g.con t))
    ((step_iff g.sym g.diag g.nd g.full).mp s)
  exact congrFun id

def cost (T : V → V → Rat) (i j : V) := max (T i j) (T j i)
noncomputable def HT (g : Valid A xs) := pairs (cost (time g)) xs

theorem cost_perm (e : ys.Perm xs) (T : V → V → Rat) :
    pairs (cost T) ys = pairs (cost T) xs := by
  induction e with
  | nil => rfl
  | cons a h ih => rw [pairs,pairs,total_perm h,ih]
  | swap a b zs =>
    have r : cost T a b = cost T b a := by
      unfold cost
      rw [Rat.max_def,Rat.max_def]
      split <;> split <;> grind
    simp only [pairs,cons_total,r]
    grind
  | trans _ _ ih jh => exact ih.trans jh

theorem realize {vs : List V} {z : List α} [Inhabited α] (nd : vs.Nodup)
    (len : z.length = vs.length) : ∃ f : V → α, vs.map f = z := by
  classical
  induction vs generalizing z with
  | nil => exact ⟨fun _ => default, by simp_all⟩
  | cons x vs ih =>
    cases z with
    | nil => simp at len
    | cons a z =>
      obtain ⟨nx,dt⟩ := List.nodup_cons.mp nd
      obtain ⟨f,h⟩ := ih dt (by simpa using len)
      refine ⟨fun i => if i=x then a else f i, ?_⟩
      rw [List.map_cons,ite_eq_left rfl,← h]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ite_eq_right (by intro eq; exact nx (eq ▸ hi))

def shape (n : Nat) (m : Mat α) : Bool :=
  m.length == n && m.all (fun l => l.length == n)

theorem realize_tab [Inhabited α] {m : Mat α} (nd : xs.Nodup)
    (all : ∀ i, i ∈ xs) (hm : shape xs.length m = true) :
    ∃ f : V → V → α, tab f xs = m := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨rows,he⟩ := realize nd (eq_of_beq h : m.length=xs.length)
  have ex (i : V) : ∃ f : V → α, xs.map f = rows i := by
    apply realize nd
    apply eq_of_beq
    apply List.all_eq_true.mp k
    rw [← he]
    exact List.mem_map.mpr ⟨_,all i,rfl⟩
  let f := fun i => Classical.choose (ex i)
  have eq : (fun i => xs.map (f i)) = rows := funext fun i => Classical.choose_spec (ex i)
  exact ⟨f,by unfold tab; rw [eq,he]⟩

def each (P : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::l,b::r => P a b && each P l r
  | _,_ => false

def every (P : α → β → γ → Bool) : List α → List β → List γ → Bool
  | [],[],[] => true
  | a::l,b::r,c::s => P a b c && every P l r s
  | _,_,_ => false

theorem each_ok {P : α → β → Bool} {f : V → α} {h : V → β}
    (k : each P (xs.map f) (xs.map h) = true) : ∀ x ∈ xs, P (f x) (h x) = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,each,Bool.and_eq_true] at k
    intro i hi
    rcases List.mem_cons.mp hi with e|e
    · subst i; exact k.1
    · exact ih k.2 _ e

theorem every_ok {P : α → β → γ → Bool} {f : V → α} {h : V → β} {w : V → γ}
    (k : every P (xs.map f) (xs.map h) (xs.map w) = true) :
    ∀ x ∈ xs, P (f x) (h x) (w x) = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,every,Bool.and_eq_true] at k
    intro i hi
    rcases List.mem_cons.mp hi with e|e
    · subst i; exact k.1
    · exact ih k.2 _ e

/-- Exclude a table by exhibiting a genuine nonconstant cut with no
    crossing edges. No unverified connectivity oracle is trusted. -/
def cutCheck (m : Adj) (s : List Bool) : Bool :=
  s.length == m.length && (s.contains false && s.contains true) &&
  each (fun c r => each (fun b z => !b || c == z) r s) s m

theorem edge_mem {a : V → V → Bool} {i j : V} (ys : List V)
    (h : (i,j) ∈ edges a ys) : a i j = true := by
  induction ys with
  | nil => simp [edges] at h
  | cons v ys ih =>
    rw [edges] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      cases e
      exact (List.mem_filter.mp hy).2
    · exact ih h

theorem cut_impossible (g : Valid A xs) (e : ys.Perm xs) {s : List Bool}
    (h : cutCheck (tab A ys) s = true) : False := by
  unfold cutCheck tab at h
  simp only [Bool.and_eq_true,List.length_map,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨len,f,t⟩,k⟩ := h
  obtain ⟨w,rfl⟩ := realize (e.nodup_iff.mpr g.nd) len
  have all (i : V) := e.mem_iff.mpr (g.full i)
  have constant (i j : V) (hij : A i j = true) : w i = w j := by
    have l := each_ok k i (all i)
    have r := each_ok l j (all j)
    simpa [hij] using r
  obtain ⟨a,_,fa⟩ := List.mem_map.mp f
  obtain ⟨b,_,tb⟩ := List.mem_map.mp t
  obtain ⟨l,p,q⟩ := g.con a b
  let u := fun i => if w i then (1:Rat) else 0
  have equality := walk_equal p u (by
    rintro ⟨i,j⟩ he
    have we := constant i j (edge_mem xs (q _ he))
    simp [u,we])
  simp [u,fa,tb] at equality

#print axioms cut_impossible
end Lollipop.Census
