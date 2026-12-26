/-
  Cycle estimates on the canonical resistance matrix. For the row
  rooted at x, a cycle through a farthest point suffices. The outside
  vertices are then bounded using that one cycle, which need not
  be a longest cycle.
-/
import AssemblyEnergy
import Reduction
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 2200000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {x y : V} {xs ys : List V}

theorem arc_sum (con : Connected E) (pre tail : List V) (ring : RingAt b x (pre++tail))
    {c : Rat} (len : c = ((pre++tail).length:Rat)+1) :
    6*c*total tail (resistance con x) ≤
      (tail.length:Rat)*(tail.length+1:Rat)*(3*c-2*tail.length-1) := by
  induction tail generalizing pre with
  | nil => simp [total] <;> grind
  | cons i tail ih =>
    have old := ih (pre++[i]) (by simpa using ring) (by simpa using len)
    have edge := parallel con ring
    have eq : c = (pre.length:Rat)+1+((tail.length:Rat)+1) := by
      rw [len,List.length_append,List.length_cons]; grind
    rw [← eq] at edge
    rw [cons_total,List.length_cons]
    have rewrite : (pre.length:Rat)+1 = c-((tail.length:Rat)+1) := by grind
    rw [rewrite] at edge
    grind

theorem cycle_sum (con : Connected E) (ring : RingAt b x xs)
    {c : Rat} (len : c = (xs.length:Rat)+1) :
    6*total (x::xs) (resistance con x) ≤ c^2-1 := by
  have h := arc_sum con [] xs ring len
  have pos : 0 < c := by have := Rat.natCast_nonneg (a:=xs.length); grind
  rw [cons_total,show resistance con x x = 0 from voltage_zero con x x]
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [len] at *
  grind

theorem cycle_distance (con : Connected E) (ring : RingAt b x xs) (mem : y ∈ x::xs) :
    4*resistance con x y ≤ (xs.length:Rat)+1 := by
  rcases List.mem_cons.mp mem with rfl|h
  · have z : resistance con y y = 0 := voltage_zero con y y
    have := Rat.natCast_nonneg (a:=xs.length)
    grind
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  have bound := parallel con ring
  have := square ((l.length:Rat)-(r.length:Rat))
  have p : 0 < (l.length:Rat)+1+((r.length:Rat)+1) := by
    have := Rat.natCast_nonneg (a:=l.length)
    have := Rat.natCast_nonneg (a:=r.length)
    grind
  apply Rat.le_of_mul_le_mul_left _ p
  rw [List.length_append,List.length_cons]
  grind

theorem sum_subset (xs ys : List V) (f : V → Rat) (nd : xs.Nodup) (dy : ys.Nodup)
    (sub : xs ⊆ ys) (nn : ∀ i ∈ ys, 0 ≤ f i) : total xs f ≤ total ys f := by
  classical
  have eq : total xs f = total xs (fun i => total ys (fun j => mark i j * f j)) := by
    apply sum_congr
    intro i hi
    rw [mark_sum ys dy i f,ite_eq_left (sub hi)]
  rw [eq,sum_swap xs ys (fun i j => mark i j * f j)]
  apply sum_le_on
  intro j hj
  have h : total xs (fun i => mark i j * f j) = total xs (fun i => mark j i * f j) := by
    apply sum_congr
    intro i _
    unfold mark
    grind
  rw [h,mark_sum xs nd j (fun _ => f j)]
  have := nn j hj
  split <;> grind

theorem row_cycle (con : Connected E) (atom : Atom b) (large : 2 ≤ width b)
    (hx : x ∈ b.ports) :
    6*total b.ports (resistance con x) ≤ width b*(width b+2) := by
  obtain ⟨y,hy,top⟩ := min_on b.ports (fun j => -resistance con x j) x hx
  obtain ⟨xs,ring,mem⟩ := common_cycle atom large hx hy
  let c := (xs.length:Rat)+1
  let p := (b.ports.length:Rat)
  have cpos : 0 ≤ c := by have := Rat.natCast_nonneg (a:=xs.length); unfold c; grind
  have size : c ≤ p := by
    have h := Rat.natCast_le_natCast.mpr (ring.2.1.length_le_of_subset ring.2.2.1)
    rw [List.length_cons,Rat.natCast_add] at h
    exact h
  have bound : 4*resistance con x y ≤ c := cycle_distance con ring mem
  have nn : ∀ i ∈ b.ports, 0 ≤ c - 4*resistance con x i := by
    intro i hi
    have := top i hi
    grind
  have outside := sum_subset (x::xs) b.ports (fun i => c - 4*resistance con x i)
    ring.2.1 b.distinct ring.2.2.1 nn
  rw [sum_sub _ (fun _ => c) (fun i => 4*resistance con x i),
      sum_sub _ (fun _ => c) (fun i => 4*resistance con x i),
      total_scalar _ 4 (resistance con x),total_scalar _ 4 (resistance con x),
      sum_constant,sum_constant,List.length_cons] at outside
  have inside := cycle_sum con ring (show c = _ from rfl)
  have slack := Rat.mul_nonneg (show 0 ≤ p-c by grind) (show 0 ≤ 2*p-c by grind)
  unfold p c at *
  unfold width
  grind

theorem kirchhoff_cycle (con : Connected E) (atom : Atom b) (large : 2 ≤ width b) :
    12*pairs (resistance con) b.ports ≤ width b*(width b+1)*(width b+2) := by
  have rows : total b.ports (fun x => 6*total b.ports (resistance con x)) ≤
      total b.ports (fun _ => width b*(width b+2)) :=
    sum_le_on _ (fun _ hx => row_cycle con atom large hx)
  rw [total_scalar _ 6 (fun x => total b.ports (resistance con x)),sum_constant,
      twice_pairs b.ports (resistance con) (fun i => voltage_zero con i i) (resistance_symm con)] at rows
  unfold width at *
  grind

theorem half (con : Connected E) (atom : Atom b) (large : 2 ≤ width b) (hx : x ∈ b.ports)
    {t sh : Rat} (ht : 0 ≤ t) (hs : 6*sh = width b*(width b+1)*(width b+2+3*t)) :
    sh ≤ 2*(sh-pairs (resistance con) b.ports-t*total b.ports (resistance con x)) :=
  Reduction.half_budget large ht (kirchhoff_cycle con atom large) (row_cycle con atom large hx) hs

#print axioms Lollipop.Assembly.row_cycle
#print axioms Lollipop.Assembly.kirchhoff_cycle
#print axioms Lollipop.Assembly.half
end Lollipop.Assembly
