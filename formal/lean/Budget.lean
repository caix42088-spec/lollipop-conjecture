import AssemblyTree
/- Actual path budget, on all integer arguments. No subadditivity or
   special shape is required as an external hypothesis. -/
namespace Lollipop.Budget
open Blocks Local
set_option maxHeartbeats 2000000
variable {N a b c : Nat}

def step (N j : Rat) : Rat :=
  (2*min j (N+1-j)-1)*j*(N+1-j)
def T (N : Nat) : Nat → Rat
  | 0 => 0
  | j+1 => T N j + step N ((j:Rat)+1)

theorem stepT (N j : Nat) : T N (j+1) = T N j + step N ((j:Rat)+1) := rfl

theorem reflect (x y : Rat) : step (x+y) (x+1) = step (x+y) y := by
  have f : x+y+1-(x+1) = y := by grind
  have g : x+y+1-y = x+1 := by grind
  unfold step
  rw [f,g,Rat.min_def,Rat.min_def]
  split <;> split <;> grind

theorem symmetric (a b : Nat) : T (a+b) (a+b) = T (a+b) a + T (a+b) b := by
  induction a generalizing b with
  | zero => simp [T] <;> grind
  | succ a ih =>
    have h := ih (b+1)
    rw [show a+(b+1)=a+1+b by omega] at h
    rw [stepT _ b] at h
    rw [stepT _ a,h]
    have r := reflect (a:Rat) ((b:Rat)+1)
    rw [show ((a+1+b:Nat):Rat)=(a:Rat)+((b:Rat)+1) by grind,r]
    grind

theorem q_le (N j : Nat) (hj : j ≤ N) : 6*T N j ≤ Q6 N j := by
  induction j with
  | zero => simp [T,Q6] <;> grind
  | succ j ih =>
    have h := ih (by omega)
    have u := Qstep N ((j:Rat)+1)
    rw [show (j:Rat)+1-1=j by grind] at u
    have p : (j:Rat)+1 ≤ N := by
      have z := Rat.natCast_le_natCast.mpr hj
      grind
    have a : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    have d : 0 ≤ (j:Rat)+1-min ((j:Rat)+1) ((N:Rat)+1-((j:Rat)+1)) := by
      rw [Rat.min_def];split <;> grind
    have nonneg := Rat.mul_nonneg (Rat.mul_nonneg d (show 0 ≤ (j:Rat)+1 by grind))
      (show 0 ≤ (N:Rat)+1-((j:Rat)+1) by grind)
    rw [T,Rat.natCast_add]
    unfold step
    grind

theorem q_eq (N j : Nat) (hj : 2*j ≤ N+1) : 6*T N j = Q6 N j := by
  induction j with
  | zero => simp [T,Q6] <;> grind
  | succ j ih =>
    have h := ih (by omega)
    have u := Qstep N ((j:Rat)+1)
    rw [show (j:Rat)+1-1=j by grind] at u
    have v := Rat.natCast_le_natCast.mpr hj
    rw [T]
    unfold step
    rw [Rat.min_def]
    split <;> grind

theorem sorted_bound (hn : 10 ≤ N) (eq : a+b+c=N) (ac : a ≤ c) (bc : b ≤ c) :
    T N N-T N a-T N b-T N c ≤ 2*(N:Rat)*a*b*c := by
  have sym := symmetric (a+b) c
  rw [eq] at sym
  by_cases az : a=0
  · subst a; simp [T] at sym ⊢;grind
  by_cases bz : b=0
  · subst b; simp [T] at sym ⊢;grind
  have h := merge_cap (N:=(N:Rat)) (a:=a) (b:=b) (c:=c)
    (by have := Rat.natCast_le_natCast.mpr hn; grind)
    (by have := congrArg (fun k : Nat => (k:Rat)) eq; grind)
    (Rat.natCast_pos.mpr (by omega)) (Rat.natCast_pos.mpr (by omega))
    (Rat.natCast_le_natCast.mpr ac) (Rat.natCast_le_natCast.mpr bc)
    (q_eq N a (by omega)) (q_eq N b (by omega))
    (T₃:=T N (a+b)) (by simpa only [Rat.natCast_add] using q_le N (a+b) (by omega))
  grind

theorem all_bound (hn : 10 ≤ N) (eq : a+b+c=N) :
    T N N-T N a-T N b-T N c ≤ 2*(N:Rat)*a*b*c := by
  by_cases ac : a ≤ c
  · by_cases bc : b ≤ c
    · exact sorted_bound hn eq ac bc
    · have := sorted_bound (a:=a) (b:=c) (c:=b) hn (by omega) (by omega) (by omega)
      grind
  · by_cases ab : a ≤ b
    · have := sorted_bound (a:=a) (b:=c) (c:=b) hn (by omega) ab (by omega)
      grind
    · have := sorted_bound (a:=c) (b:=b) (c:=a) hn (by omega) (by omega) (by omega)
      grind

noncomputable def lift (x : Rat) : Nat := by
  classical
  exact if h : IsCount x then Classical.choose h else 0

theorem lift_cast (x : Nat) : lift (x:Rat) = x := by
  have k : IsCount (x:Rat) := ⟨x,rfl⟩
  unfold lift
  rw [dite_eq_left k]
  exact Rat.natCast_inj.mp (Classical.choose_spec k).symm

noncomputable def P (N : Nat) (q x : Rat) : Rat :=
  q*s6 ((N:Rat)+1) x / 6 - T N (lift x)

theorem six (N x : Nat) (q : Rat) :
    6*P N q x = q*s6 ((N:Rat)+1) x - 6*T N x := by
  unfold P
  rw [lift_cast]
  have := Rat.div_mul_cancel (a:=q*s6 ((N:Rat)+1) x) (b:=6) (by decide)
  grind

theorem merge (hn : 10 ≤ N) {q : Rat} (hq : 3*(N:Rat) ≤ q) (ab : a+b ≤ N) :
    q*(a:Rat)*b*((N:Rat)-a-b) ≤ 3*(P N q ((a:Rat)+b)-P N q a-P N q b) := by
  let c := N-(a+b)
  have eq : a+b+c=N := by unfold c; omega
  have sym := symmetric (a+b) c
  rw [eq] at sym
  have bound := all_bound hn eq
  have z := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ q-3*N by grind)
      (Rat.natCast_nonneg (a:=a))) (Rat.natCast_nonneg (a:=b))) (Rat.natCast_nonneg (a:=c))
  have f : (c:Rat)=(N:Rat)-a-b := by
    have t := congrArg (fun n : Nat => (n:Rat)) eq
    grind
  rw [f] at z bound
  have e := sum_merge N a b
  have y := congrArg (fun r : Rat => q*r) e
  have u := six N a q
  have v := six N b q
  have w := six N (a+b) q
  rw [Rat.natCast_add] at w
  grind

noncomputable def law (N : Nat) (q : Rat) (hn : 10 ≤ N) (hq : 3*(N:Rat) ≤ q) : Law where
  q := q
  N := N
  P := P N q
  order := Rat.natCast_nonneg
  edges := by have := Rat.natCast_nonneg (a:=N);grind
  empty := by
    have e := six N 0 q
    simp [s6,T] at e
    grind
  merge := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩ _ _ h
    exact merge hn hq (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add];exact h))

theorem increment (N a : Nat) (q : Rat) :
    P N q ((a:Rat)+1)-P N q a =
      ((a:Rat)+1)*((N:Rat)-a)*(q+1-2*min ((a:Rat)+1) ((N:Rat)-a)) := by
  have x := six N a q
  have y := six N (a+1) q
  rw [T,Rat.natCast_add] at y
  unfold step at y
  rw [show (N:Rat)+1-((a:Rat)+1)=(N:Rat)-a by grind] at y
  unfold s6 at *
  grind

theorem parameters {V : Type} {E : List (Network.Edge V)} {vs : List V}
    (d : vs.Nodup) (all : ∀ i, i ∈ vs) (len : vs.length=N+1)
    (hn : 10 ≤ N) (hq : 3*(N:Rat) ≤ 2*(E.length:Rat)) :
    Assembly.Parameters E vs (law N _ hn hq) := by
  refine ⟨d,all,?_,rfl,?_⟩
  · change (vs.length:Rat)=(N:Rat)+1
    rw [len];grind
  · rintro _ ⟨a,rfl⟩ _ _
    exact increment N a _
#print axioms parameters
end Lollipop.Budget
