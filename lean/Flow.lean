/-
  Identities for deleting a minimum-degree vertex (Section 5.3).
  The variance identity holds for an arbitrary number of currents and
  edges, expressed as a list of coordinates for each edge. Current
  conservation and the interpretation of potential differences as flows
  are the graph-theoretic inputs in the manuscript.
-/
import Init
namespace Lollipop.Flow
set_option maxHeartbeats 2500000

def squares : List Rat → Rat
  | [] => 0
  | a::as => a^2 + squares as

def row (a : Rat) : List Rat → Rat
  | [] => 0
  | b::bs => (a-b)^2 + row a bs

def gaps : List Rat → Rat
  | [] => 0
  | a::as => row a as + gaps as

theorem row_formula (a : Rat) (xs : List Rat) :
    row a xs=(xs.length:Rat)*a^2-2*a*xs.sum+squares xs := by
  induction xs with
  | nil => simp [row,squares] <;> grind
  | cons x xs ih =>
    rw [row,ih,squares,List.sum_cons,List.length_cons]
    grind

theorem variance (xs : List Rat) :
    gaps xs=(xs.length:Rat)*squares xs-xs.sum^2 := by
  induction xs with
  | nil => simp [gaps,squares] <;> grind
  | cons x xs ih =>
    rw [gaps,row_formula,ih,squares,List.sum_cons,List.length_cons]
    grind

def energy (xs : List Rat) := xs.sum^2

theorem sum_variance (es : List (List Rat)) (d : Rat)
    (count : ∀ xs ∈ es, (xs.length:Rat)=d) :
    (es.map energy).sum + (es.map gaps).sum = d*(es.map squares).sum := by
  induction es with
  | nil => simp <;> grind
  | cons xs es ih =>
    have dc := count xs List.mem_cons_self
    have old := ih (fun ys hy => count ys (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    rw [variance,dc]
    unfold energy at *
    grind

/-- For a fixed endpoint in J, d^2 R is bounded by d plus the
    energy of the unnormalised sum of the d currents inside J. The
    sum of gaps is at least choose(d,2)*2/h by complete-graph comparison. -/
theorem deletion (es : List (List Rat)) {d h R T : Rat}
    (count : ∀ xs ∈ es, (xs.length:Rat)=d)
    (hd : 0 < d) (hh : 0 < h)
    (flow : d^2*R ≤ d+(es.map energy).sum)
    (separation : d*(d-1) ≤ h*(es.map gaps).sum)
    (ht : (es.map squares).sum ≤ T) :
    d*h*R ≤ h*T + (h+1-d) := by
  have h1 := sum_variance es d count
  have h2 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt hd)
  have h3 : d^2*R + (es.map gaps).sum ≤ d+d*T := by grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hh)
  apply Rat.le_of_mul_le_mul_left _ hd
  grind

theorem diameter {d h R T M : Rat} (hh : 0 < h)
    (pt : d*h*R ≤ h*T+(h+1-d)) (upper : T ≤ d*M) :
    d*h*(R-M) ≤ h+1-d := by
  have := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt hh)
  grind

/-- Sum the pointwise bounds over the h possible endpoints in J. -/
theorem rows (ys : List (Rat × Rat)) {d h : Rat}
    (bound : ∀ x ∈ ys, d*h*x.1 ≤ h*x.2 + (h+1-d)) :
    d*h*(ys.map Prod.fst).sum ≤
        h*(ys.map Prod.snd).sum + (ys.length:Rat)*(h+1-d) := by
  induction ys with
  | nil => simp <;> grind
  | cons x ys ih =>
    have a := bound x List.mem_cons_self
    have b := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    grind

theorem row_bound (ys : List (Rat × Rat)) {d h D : Rat}
    (hh : 0 < h) (count : (ys.length:Rat)=h)
    (pt : ∀ x ∈ ys, d*h*x.1 ≤ h*x.2+(h+1-d))
    (upper : (ys.map Prod.snd).sum ≤ d*D) :
    d*((ys.map Prod.fst).sum-D) ≤ h+1-d := by
  have hr := rows ys pt
  rw [count] at hr
  have := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt hh)
  apply Rat.le_of_mul_le_mul_left _ hh
  grind

/-- The convexity step used when two half-flows inside J are combined. -/
theorem convex (xs : List (Rat × Rat)) :
    (xs.map (fun x => (x.1+x.2)^2)).sum ≤
    2*(xs.map (fun x => x.1^2+x.2^2)).sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    have sq : 0 ≤ (x.1-x.2)^2 := by
      by_cases h : 0 ≤ x.1-x.2
      · exact Rat.pow_nonneg h
      · have := Rat.pow_nonneg (n:=2) (show 0 ≤ x.2-x.1 by grind)
        grind
    simp only [List.map_cons,List.sum_cons]
    grind

/-- At a block vertex minimizing the expected time to the target among
    block vertices distinct from it, every neighbor except possibly that
    target has time at least H. A neighbor in an exterior branch returns
    first to this vertex. After omitting at most one neighbor, it suffices
    to use the displayed first-step inequality. -/
theorem hit_lower {H degree δ : Rat} (hd : δ ≤ degree)
    (step : degree + (degree-1)*H ≤ degree*H) : δ ≤ H := by
  grind

#print axioms Lollipop.Flow.deletion
#print axioms Lollipop.Flow.diameter
#print axioms Lollipop.Flow.row_bound
#print axioms Lollipop.Flow.convex
#print axioms Lollipop.Flow.hit_lower

end Lollipop.Flow
