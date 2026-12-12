/-
  Weighted counts and the equality criterion for a complete block with trees.
  A list contains the numbers of external vertices at its successive vertices.
  All clique-segment costs below are multiplied by the positive clique size p.
-/
import Init
namespace Lollipop.Clique
set_option maxHeartbeats 3500000

abbrev Kernel := Rat → Rat → Rat

def row (f : Kernel) (a : Rat) : List Rat → Rat
  | [] => 0
  | b::bs => f a b + row f a bs

def tot (f : Kernel) : List Rat → Rat
  | [] => 0
  | a::as => row f a as + tot f as

def size (zs : List Rat) := (zs.length:Rat)
def mass (zs : List Rat) := zs.sum
def cross (zs : List Rat) := tot (fun i j => i*j) zs

def Nonneg (zs : List Rat) : Prop := ∀ z ∈ zs, 0 ≤ z

theorem size_cons (a : Rat) (zs : List Rat) : size (a::zs) = 1+size zs := by
  unfold size
  rw [List.length_cons]
  grind

theorem mass_cons (a : Rat) (zs : List Rat) : mass (a::zs) = a+mass zs := by
  unfold mass
  rw [List.sum_cons]

theorem row_mul (a : Rat) (zs : List Rat) :
    row (fun i j => i*j) a zs = a*mass zs := by
  induction zs with
  | nil => simp [mass,row] <;> grind
  | cons b bs ih => rw [row, mass_cons, ih]; grind

theorem cross_cons (a : Rat) (zs : List Rat) :
    cross (a::zs) = a*mass zs + cross zs := by
  unfold cross
  rw [tot, row_mul]

theorem nonnegative {zs : List Rat} (nn : Nonneg zs) : 0 ≤ mass zs ∧ 0 ≤ cross zs := by
  induction zs with
  | nil => simp [mass,cross,tot] <;> grind
  | cons a zs ih =>
    have ha := nn a List.mem_cons_self
    obtain ⟨hm,hx⟩ := ih (fun z hz => nn z (List.mem_cons_of_mem _ hz))
    rw [mass_cons,cross_cons]
    exact ⟨Rat.add_nonneg ha hm, Rat.add_nonneg (Rat.mul_nonneg ha hm) hx⟩

theorem point_bound {zs : List Rat} (nn : Nonneg zs) : ∀ z ∈ zs, z ≤ mass zs := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    have ha := nn a List.mem_cons_self
    have tail : Nonneg zs := fun z hz => nn z (List.mem_cons_of_mem _ hz)
    have hm := (nonnegative tail).1
    intro z hz
    rw [mass_cons]
    rcases List.mem_cons.mp hz with e|mem
    · grind
    · have := ih tail z mem
      grind

def occupied : List Rat → Nat
  | [] => 0
  | a::zs => (if 0 < a then 1 else 0)+occupied zs

theorem zero_mass {zs : List Rat} (nn : Nonneg zs) (hm : mass zs=0) :
    occupied zs=0 := by
  induction zs with
  | nil => rfl
  | cons a zs ih =>
    have ha := nn a List.mem_cons_self
    have tail : Nonneg zs := fun z hz => nn z (List.mem_cons_of_mem _ hz)
    have h := (nonnegative tail).1
    rw [mass_cons] at hm
    rw [occupied,ih tail (by grind)]
    split <;> grind

theorem single_root {zs : List Rat} (nn : Nonneg zs) (hx : cross zs=0) :
    occupied zs ≤ 1 := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons a zs ih =>
    have ha := nn a List.mem_cons_self
    have tail : Nonneg zs := fun z hz => nn z (List.mem_cons_of_mem _ hz)
    obtain ⟨hm,hx'⟩ := nonnegative tail
    rw [cross_cons] at hx
    rw [occupied]
    split
    · rename_i pos
      have z : mass zs=0 := by
        have le : mass zs ≤ 0 := by
          apply Rat.le_of_mul_le_mul_left _ pos
          grind
        grind
      rw [zero_mass tail z]
      decide
    · have p := Rat.mul_nonneg ha hm
      have small := ih tail (by grind)
      omega

theorem tot_mono {f g : Kernel} {zs : List Rat}
    (h : ∀ a ∈ zs, ∀ b ∈ zs, f a b ≤ g a b) :
    tot f zs ≤ tot g zs := by
  have hr (a : Rat) (xs : List Rat) (r : ∀ b ∈ xs, f a b ≤ g a b) :
      row f a xs ≤ row g a xs := by
    induction xs with
    | nil => exact Rat.le_refl
    | cons b bs ih =>
      have t := ih (fun j hj => r j (List.mem_cons_of_mem _ hj))
      have s := r b List.mem_cons_self
      rw [row,row]
      grind
  induction zs with
  | nil => exact Rat.le_refl
  | cons a zs ih =>
    have head := hr a zs (fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb))
    have tail := ih (fun b hb c hc =>
      h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
    rw [tot,tot]
    grind

/-- A symmetric quadratic kernel suffices for all three pair counts. -/
def shape (c b d e : Rat) : Kernel := fun i j =>
  c+b*(i+j)+d*(i^2+j^2)+e*i*j

theorem shape_row (a c b d e : Rat) (zs : List Rat) :
    row (shape c b d e) a zs = size zs*(c+b*a+d*a^2) +
      (b+e*a)*mass zs+d*((mass zs)^2-2*cross zs) := by
  induction zs with
  | nil => simp [size,mass,cross,tot,row] <;> grind
  | cons j js ih =>
    rw [row,ih,size_cons,mass_cons,cross_cons]
    unfold shape
    grind

theorem shape_total (c b d e : Rat) (zs : List Rat) :
    2*tot (shape c b d e) zs =
    c*size zs*(size zs-1)+2*b*(size zs-1)*mass zs+
    2*d*(size zs-1)*((mass zs)^2-2*cross zs)+2*e*cross zs := by
  induction zs with
  | nil => simp [size,mass,cross,tot] <;> grind
  | cons a zs ih =>
    rw [tot,shape_row,size_cons,mass_cons,cross_cons]
    grind

def segment (p t i j : Rat) := p*(p-1)+2*(t+i-j)
def internal (p t : Rat) : Kernel :=
  fun i j => max (segment p t i j) (segment p t j i)
def mixed (p t : Rat) : Kernel :=
  fun i j => j*segment p t i j+i*segment p t j i
def external (p t : Rat) : Kernel :=
  fun i j => i*j*internal p t i j

theorem mixed_exact (zs : List Rat) {p t : Rat} (sp : size zs=p) (sm : mass zs=t) :
    tot (mixed p t) zs = p*(t*(p-1)^2+4*cross zs) := by
  have he : mixed p t = shape 0 (p*(p-1)+2*t) (-2) 4 := by
    funext i j
    unfold mixed shape segment
    grind
  rw [he]
  have hf := shape_total 0 (p*(p-1)+2*t) (-2) 4 zs
  rw [sp,sm] at hf
  grind

theorem internal_bound (zs : List Rat) {p t : Rat} (sp : size zs=p) (sm : mass zs=t)
    (nn : Nonneg zs) :
    2*tot (internal p t) zs ≤ p^2*(p-1)^2+2*t*(p-1)*(p+2) := by
  have w : tot (internal p t) zs ≤ tot (shape (p*(p-1)+2*t) 2 0 0) zs := by
    apply tot_mono
    intro a ha b hb
    have hw := nn a ha
    have hz := nn b hb
    unfold internal shape segment
    rw [Rat.max_def]
    split <;> grind
  have h := shape_total (p*(p-1)+2*t) 2 0 0 zs
  rw [sp,sm] at h
  grind

theorem external_bound (zs : List Rat) {p t : Rat} (sm : mass zs=t) (nn : Nonneg zs) :
    tot (external p t) zs ≤ (p*(p-1)+4*t)*cross zs := by
  have w : tot (external p t) zs ≤ tot (shape 0 0 0 (p*(p-1)+4*t)) zs := by
    apply tot_mono
    intro a ha b hb
    have hw := nn a ha
    have hz := nn b hb
    have x := point_bound nn a ha
    have y := point_bound nn b hb
    have h : internal p t a b ≤ p*(p-1)+4*t := by
      unfold internal segment
      rw [Rat.max_def]
      split <;> grind
    have tail := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg hw hz)
    unfold external shape
    grind
  have h := shape_total 0 0 0 (p*(p-1)+4*t) zs
  grind

/-- A single bridge is enough to offset any reverse advantage in the clique. -/
theorem outward {p m t z a b : Rat} (hp : 0 < p) (hz : z ≤ t)
    (ha : 0 ≤ a) (hb : b ≤ t) (cond : 2*t ≤ p*(m-2*t+1)) :
    p*(2*z-1)+segment p t b a ≤ p*(2*m-2*z+1)+segment p t a b := by
  have w := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt hp)
  unfold segment
  grind

def twicePScore (p t P : Rat) :=
  2*p*P+p^2*(p-1)^2+2*t*(p-1)*(p+2)+2*p*t*(p-1)^2

/-- All costs at equality. P is the single-chain bridge budget and B is the
    actual bridge bound. Tightness forces one occupied root at most, and B=P.
    In particular any strict branching loss contradicts extremality. -/
theorem equality {zs : List Rat} {p t m P B H : Rat}
    (sp : size zs=p) (sm : mass zs=t) (nn : Nonneg zs)
    (hp : 0 < p)
    (strict : 3*((p+3)*p+4*t) < 2*m*(p-1)*p)
    (bridges : 3*B ≤ 3*P-2*m*(p-1)*cross zs)
    (count : p*H ≤ p*B+tot (internal p t) zs+tot (mixed p t) zs+tot (external p t) zs)
    (extremal : twicePScore p t P ≤ 2*p*H) :
    cross zs=0 ∧ occupied zs ≤ 1 ∧ B=P ∧ twicePScore p t P=2*p*H := by
  have inn := internal_bound zs sp sm nn
  have out := external_bound (p:=p) zs sm nn
  have mix := mixed_exact zs sp sm
  have xp := (nonnegative nn).2
  have bd := Rat.mul_le_mul_of_nonneg_left bridges (Rat.le_of_lt hp)
  have xc : cross zs=0 := by
    apply Classical.byContradiction
    intro ne
    have loss := Rat.mul_lt_mul_of_pos_right strict (show 0 < cross zs by grind)
    unfold twicePScore at extremal
    grind
  have one := single_root nn xc
  rw [xc] at bridges out mix
  have tight : B=P := by
    have ub : B ≤ P := by grind
    have lb : P ≤ B := by
      apply Rat.le_of_mul_le_mul_left _ hp
      unfold twicePScore at extremal
      grind
    exact Rat.le_antisymm ub lb
  refine ⟨xc,one,tight,?_⟩
  unfold twicePScore at *
  rw [tight] at count
  grind

/-- The strict loss in (4) applies to two positive children of a genuine branch. -/
theorem branch {m a b N Pa Pb Pab : Rat}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hsize : a+b < N)
    (merge : 2*m*a*b*(N-a-b) ≤ 3*(Pab-Pa-Pb)) : Pa+Pb < Pab := by
  have pos := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hm ha) hb) (show 0 < N-a-b by grind)
  grind

#print axioms Lollipop.Clique.equality
#print axioms Lollipop.Clique.branch
#print axioms Lollipop.Clique.outward

end Lollipop.Clique
