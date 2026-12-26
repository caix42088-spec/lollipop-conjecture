/-
  Restrict Dirichlet energy to a simple cycle. Each arc is bounded by
  completing squares, without dividing by the potential difference.
-/
import AssemblyCycle
namespace Lollipop.Assembly
open Network Local
set_option maxHeartbeats 2200000
variable {V : Type} {E : List (Edge V)} {b : Piece E} {x y z : V} {xs ys : List V}

def power (φ : V → Rat) : V → List V → V → Rat
  | x, [], y => (φ x - φ y)^2
  | x, i::is, y => (φ x-φ i)^2 + power φ i is y

theorem power_join (φ : V → Rat) (x y z : V) (xs ys : List V) :
    power φ x (xs++y::ys) z = power φ x xs y + power φ y ys z := by
  induction xs generalizing x with
  | nil => rfl
  | cons i xs ih => rw [List.cons_append,power,power,ih]; grind

theorem power_bound (φ : V → Rat) (x y : V) (xs : List V) (a c : Rat) :
    2*c*a*(φ x-φ y) ≤ c^2*power φ x xs y + ((xs.length:Rat)+1)*a^2 := by
  induction xs generalizing x with
  | nil =>
    have := square (c*(φ x-φ y)-a)
    rw [power,List.length_nil]
    grind
  | cons i xs ih =>
    have := square (c*(φ x-φ i)-a)
    have := ih i
    rw [power,List.length_cons]
    grind

theorem Arc.without [DecidableEq V] (a : Arc E x xs y) (e : Edge V)
    (away : e.1 ∉ x::xs++[y] ∨ e.2 ∉ x::xs++[y]) : Arc (E.erase e) x xs y := by
  have lift (i j : V) (hi : i ∈ x::xs++[y]) (hj : j ∈ x::xs++[y]) (h : Adj E i j) :
      Adj (E.erase e) i j := by
    unfold Adj at *
    rw [List.mem_erase_of_ne (show (i,j) ≠ e by grind),
        List.mem_erase_of_ne (show (j,i) ≠ e by grind)]
    exact h
  clear away
  induction a with
  | last h => exact .last (lift _ _ (by simp) (by simp) h)
  | step h tail ih =>
    refine .step (lift _ _ (by simp) (by simp) h) (ih ?_)
    intro i j hi hj
    exact lift i j (by grind) (by grind)

theorem pick_edge (h : Adj E x y) : ∃ e ∈ E, e = (x,y) ∨ e = (y,x) := by
  rcases h with a|a
  · exact ⟨_,a,.inl rfl⟩
  · exact ⟨_,a,.inr rfl⟩

theorem consume [DecidableEq V] (φ : V → Rat) {e : Edge V} (h : e ∈ E)
    (a : e = (x,y) ∨ e = (y,x)) :
    sumE E (test φ φ) = (φ x-φ y)^2 + sumE (E.erase e) (test φ φ) := by
  rw [sum_perm (List.perm_cons_erase h),sum_cons]
  rcases a with rfl|rfl <;> simp only [test] <;> grind

theorem power_path (φ : V → Rat) (a : Arc E x xs y) (nd : (x::xs++[y]).Nodup) :
    power φ x xs y ≤ sumE E (test φ φ) := by
  classical
  induction xs generalizing x E with
  | nil =>
    cases a with
    | last h =>
      obtain ⟨e,he,eq⟩ := pick_edge h
      rw [consume φ he eq,power]
      have := (energy_zero_edges (E.erase e) φ).1
      grind
  | cons i xs ih =>
    cases a with
    | step h tail =>
      obtain ⟨e,he,eq⟩ := pick_edge h
      have n : x ∉ i::xs++[y] := (List.nodup_cons.mp nd).1
      have q := tail.without e (by rcases eq with rfl|rfl; exact .inl n; exact .inr n)
      have := ih q (List.nodup_cons.mp nd).2
      rw [consume φ he eq,power]
      grind

theorem power_ring (φ : V → Rat) (h : RingAt b x xs) :
    power φ x xs x ≤ sumE E (test φ φ) := by
  classical
  obtain ⟨a,nd,_,n⟩ := h
  cases xs with
  | nil => simp at n
  | cons i xs =>
    cases xs with
    | nil => simp at n
    | cons j xs =>
      cases a with
      | step first tail =>
        cases tail with
        | step second rest =>
          obtain ⟨e,he,eq⟩ := pick_edge first
          have path : (i::j::xs++[x]).Nodup :=
            (List.perm_append_comm (l₁ := i::j::xs) (l₂ := [x])).nodup_iff.mpr nd
          have off : i ∉ j::xs++[x] := (List.nodup_cons.mp path).1
          have neq : j ≠ x := by simp at nd; grind
          have ij : Adj (E.erase e) i j := by
            unfold Adj at *
            rw [List.mem_erase_of_ne (show (i,j) ≠ e by grind),
              List.mem_erase_of_ne (show (j,i) ≠ e by grind)]
            exact second
          have q := rest.without e (by rcases eq with rfl|rfl; exact .inr off; exact .inl off)
          have old := power_path φ (.step ij q) path
          rw [consume φ he eq,power]
          grind

private theorem finish (a d r s p q : Rat)
    (hp : 2*(a+d)*d*(r-s) ≤ (a+d)^2*p+a*d^2)
    (hq : 2*(a+d)*(-a)*(s-r) ≤ (a+d)^2*q+d*(-a)^2)
    (hl : (a+d)^2*(p+q) ≤ (a+d)^2*(r-s))
    (z : s=0) : (a+d)*((a+d)*r) ≤ (a+d)*(a*d) := by subst s; grind

theorem parallel (con : Connected E) (h : RingAt b x (xs++y::ys)) :
    ((xs.length:Rat)+1+((ys.length:Rat)+1))*resistance con x y ≤
      ((xs.length:Rat)+1)*((ys.length:Rat)+1) := by
  let φ := voltage con x y
  let a := (xs.length:Rat)+1
  let d := (ys.length:Rat)+1
  let c := a+d
  have t := power_ring φ h
  have eq : sumE E (test φ φ) = φ x - φ y := voltage_current con x y φ
  rw [power_join,eq] at t
  have p := power_bound φ x y xs d c
  have q := power_bound φ y x ys (-a) c
  have l := Rat.mul_le_mul_of_nonneg_left t (square c)
  have z : φ y = 0 := voltage_zero con x y
  have cp : 0 < c := by
    have := Rat.natCast_nonneg (a:=xs.length)
    have := Rat.natCast_nonneg (a:=ys.length)
    unfold c a d
    grind
  change 2*c*d*(φ x-φ y) ≤ c^2 * power φ x xs y + a*d^2 at p
  change 2*c*(-a)*(φ y-φ x) ≤ c^2 * power φ y ys x + d*(-a)^2 at q
  change c*φ x ≤ a*d
  apply Rat.le_of_mul_le_mul_left _ cp
  exact finish a d _ _ _ _ p q l z

#print axioms Lollipop.Assembly.parallel
end Lollipop.Assembly
