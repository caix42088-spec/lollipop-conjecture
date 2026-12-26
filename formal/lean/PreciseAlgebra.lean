import PreciseCast
import AssemblyPrecise

namespace Lollipop.PreciseGrid
open Assembly
set_option maxHeartbeats 2400000
variable {N h a b y x r L H W U F G z K D p q B J A M K₀ D₀ : Rat}

private theorem vertex {e v s j : Rat} (bp : 0 < B)
    (d : 16*B*e*v+(max 0 s)^2 < 0)
    (nj : 0 ≤ j) (yes : 0 ≤ 2*e*v+s*j-2*B*j^2) : False := by
  have q := Rat.mul_le_mul_of_nonneg_right (show s ≤ max 0 s by rw [Rat.max_def];split <;> grind) nj
  have f := Rat.mul_nonneg (Rat.le_of_lt bp) (show 0 ≤ 2*e*v+max 0 s*j-2*B*j^2 by grind)
  have := Exterior.square (4*B*j-max 0 s)
  grind

theorem broad (hh : 2≤h) (fit : h≤N) (ma : 0≤A) (aa : a≤A) (ab : A≤b)
    (rc : Radius h A K D M) (py : 0<y) (cap : y*M ≤ x)
    (ck : 12*K ≤ h*(h+1)*(h+2)) (cd : 6*D ≤ h*(h+2))
    (er : 2*r=h*(h-1)-2*A) (rp : 0 < r) (lr : r ≤ L)
    (ps : F-K-(N-h)*D ≤ W)
    (weak : G-deduction h (N-h) (max 2 (h-A)) ≤ 2*N*(F-K-(N-h)*D))
    (target : z ≤ 6*H)
    (bound : r*H ≤ Blocks.bound N W U (F-K-(N-h)*D)
      (G-deduction h (N-h) (max 2 (h-A))) r L)
    (check : Rejected N (h*(h-1)-2*a) y (6*W) (6*U) z
      (Medium.lowerB N h b (6*F) x y) (Medium.upperY N h b (6*G) y)) : False := by
  obtain ⟨l,d⟩ := Medium.relaxed (F:=F) (G:=G) hh fit py ma ab rc cap ck cd
  have e : 2*r ≤ h*(h-1)-2*a := by grind
  have c := Medium.scale (by grind : 0≤N) rp lr e py l d ps weak check.1 target Rat.le_refl bound
  let B := Medium.lowerB N h b (6*F) x y
  let J := Medium.upperY N h b (6*G) y
  let e := h*(h-1)-2*a
  let v := (2*N+e)*(2*y*(6*W)-B)-2*y*(6*U+z)+J
  let s := 4*y*e*(6*W)-(4*e+4*N)*B+2*J
  have vc : v=(2*N+e)*(12*y*W-B)-12*y*U-2*y*z+J := by unfold v; grind
  have sc : s=2*e*(12*y*W)-(4*e+4*N)*B+2*J := by unfold s; grind
  obtain ⟨j,nj,_,yes⟩ := c.shift vc sc
  exact vertex check.1 check.2 nj yes

private theorem finer (rp : 0<r) (lr : r≤L)
    (target : z ≤ 6*H) (py : 0 < y)
    (upper : 12*y*(r*H) ≤ r*(2*(N+L)*(12*y*W)-12*y*U)-L*(2*(N+L)*B-J))
    (check : Rejected N (2*r) y (6*W) (6*U) z B J) : False := by
  have le := Rat.mul_le_mul_of_nonneg_left target
    (Rat.mul_nonneg (Rat.le_of_lt rp) (Rat.le_of_lt py))
  apply vertex check.1 check.2 (j:=2*(L-r)) (by grind)
  grind

theorem substituted (hh : 2≤h) (py : 0<y) (cap : y*M ≤ x)
    (rc : Radius h a K₀ D₀ M) (ck : 12*K₀ ≤ h*(h+1)*(h+2)) (cd : 6*D₀ ≤ h*(h+2))
    (test : Caps h a x y K D p q) :
    ∃ k d : Rat, 12*y*k=K ∧ 12*y*d=D ∧ K₀ ≤ k ∧ D₀ ≤ d ∧
       4*(k-h) ≤ a*(h+1) ∧ 4*d ≤ h*(h+1) ∧
       p ≤ 12*y*(4*(k-h)^2/a) ∧ q ≤ 12*y*(4*d^2/h) := by
  obtain ⟨pa,kc,dc,ka,da,kp,dp⟩ := test
  have pos : 0 < 12*y := by grind
  let k := K/(12*y)
  let d := D/(12*y)
  have ke : 12*y*k=K := by unfold k; rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have de : 12*y*d=D := by unfold d; rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have hn : 0≤h := by grind
  have yn := Rat.le_of_lt py
  have k₁ := Rat.mul_le_mul_of_nonneg_left rc.Kcap yn
  have d₁ := Rat.mul_le_mul_of_nonneg_left rc.Dcap yn
  have k₂ := Rat.mul_le_mul_of_nonneg_left ck yn
  have d₂ := Rat.mul_le_mul_of_nonneg_left cd yn
  have k₃ := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt pa)
  have d₃ := Rat.mul_le_mul_of_nonneg_left cap hn
  have s := Rat.mul_le_mul_of_nonneg_left rc.cycle yn
  have sa := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt pa)
  have sh := Rat.mul_le_mul_of_nonneg_left s hn
  refine ⟨k,d,ke,de,?_,?_,?_,?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [Rat.min_def,Rat.min_def] at kc
    split at kc <;> first | grind | split at kc <;> grind
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [Rat.min_def,Rat.min_def] at dc
    split at dc <;> first | grind | split at dc <;> grind
  · apply Rat.le_of_mul_le_mul_left _ pos; grind
  · apply Rat.le_of_mul_le_mul_left _ pos; grind
  · apply Rat.le_of_mul_le_mul_right _ pa
    rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pa)]
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [← ke] at kp
    grind
  · have ph : 0 < h := by grind
    apply Rat.le_of_mul_le_mul_right _ ph
    rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt ph)]
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [← de] at dp
    grind


private theorem push_max {m t k l : Rat} (le : m ≤ 12*y*k) (le' : t ≤ 12*y*l)
    (py : 0<y) : max m t ≤ 12*y*max k l := by
  have p : 0≤12*y := by grind
  have v := Rat.mul_le_mul_of_nonneg_left (show k≤max k l by rw [Rat.max_def]; split <;> grind) p
  have w := Rat.mul_le_mul_of_nonneg_left (show l≤max k l by rw [Rat.max_def]; split <;> grind) p
  rw [Rat.max_def]
  split <;> grind

private theorem pay {k d δ : Rat} (py : 0<y) (ke : 12*y*k=K) (de : 12*y*d=D)
    (kp : p ≤ 12*y*(4*(k-h)^2/a)) (dp : q ≤ 12*y*(4*d^2/h)) (fit : h≤N) :
    12*y*refined h (N-h) (N+L) a δ k d ≤
       2*(N+L)*(K+(N-h)*D)-max (6*y*δ*h*(h+1)) (6*y*δ*(h*(h+1)-2*a)+p)
       -(N-h)*max (12*y*δ*h) q := by
  have pair := push_max (k:=δ*Assembly.choose (h+1)) (l:=δ*(Assembly.choose (h+1)-a)+4*(k-h)^2/a)
      (show 6*y*δ*h*(h+1) ≤ _ by unfold Assembly.choose; grind)
      (show 6*y*δ*(h*(h+1)-2*a)+p ≤ _ by unfold Assembly.choose; grind) py
  have row := push_max (k:=δ*h) (show 12*y*δ*h ≤ _ by grind) dp py
  have t := Rat.mul_le_mul_of_nonneg_left row (show 0 ≤ N-h by grind)
  unfold refined
  rw [← ke,← de]
  grind

theorem sharp (hh : 2≤h) (fit : h≤N) (py : 0<y) (cap : y*M ≤ x)
    (rc : Radius h a K₀ D₀ M) (ck : 12*K₀ ≤ h*(h+1)*(h+2)) (cd : 6*D₀ ≤ h*(h+2))
    (er : 2*r=h*(h-1)-2*a) (rp : 0 < r) (lr : r ≤ L) (target : z ≤ 6*H)
    (bound : ∀ k d : Rat, 0<a → K₀≤k → D₀≤d → 4*(k-h) ≤ a*(h+1) → 4*d ≤ h*(h+1) →
      r*H ≤ r*(2*(N+L)*W-U)-L*(2*(N+L)*F-G-refined h (N-h) (N+L) a (max 2 (h-a)) k d))
    (check : Fine N h a (6*W) (6*F) (6*U) (6*G) z x y K D p q) : False := by
  obtain ⟨c,rej⟩ := check
  obtain ⟨k,d,ke,de,lk,ld,bk,bd,kp,dp⟩ := substituted hh py cap rc ck cd c
  have m := bound k d c.1 lk ld bk bd
  have w := pay (δ:=max 2 (h-a)) (L:=L) py ke de kp dp fit
  have f := Rat.mul_le_mul_of_nonneg_left w (show 0≤L by grind)
  have u := Rat.mul_le_mul_of_nonneg_left m (show 0≤12*y by grind)
  rw [← er] at rej
  refine finer rp lr target py ?_ rej
  grind

#print axioms sharp
#print axioms broad
end Lollipop.PreciseGrid