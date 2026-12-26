/-
  Summing the core part of the all-parameter directed score.
  We clear the common denominator p (or p(p-2) in the deleted model).
  U, Z and R denote an ordinary vertex, vertex zero and the root.
-/
import PathHitScore
namespace Lollipop.Graph.PathHit
open Local
set_option maxHeartbeats 3000000

def factor (p : Nat) (del : Bool) : Rat := if del then (p : Rat)-2 else 1
def scale (p : Nat) (del : Bool) : Rat := (p : Rat) * factor p del
def scaled (n p : Nat) (del : Bool) (i j : Nat) := scale p del * time n p del i j

def UU (n p : Nat) (del : Bool) := mass n p del * factor p del
def UZ (n p : Nat) (del : Bool) :=
  UU n p del + defect del * (factor p del + 2 * tail n p + mass n p del)
def ZU (n p : Nat) (del : Bool) :=
  UU n p del - defect del * (factor p del + 2 * tail n p)
def RU (n p : Nat) (del : Bool) :=
  UU n p del + (2 * tail n p - defect del) * factor p del + defect del * 2 * tail n p
def UR (n p : Nat) (del : Bool) :=
  UU n p del - (2 * tail n p - defect del) * factor p del -
    defect del * (2 * tail n p - mass n p del)
def RZ (n p : Nat) (del : Bool) :=
  RU n p del + defect del * (factor p del + 2 * tail n p + 2 * mass n p del)
def ZR (n p : Nat) (del : Bool) :=
  UR n p del - defect del * (factor p del + 2 * tail n p - mass n p del)

theorem scaled_gap {n p k : Nat} {del : Bool} (hd : del = true → 4 ≤ p) :
    factor p del * gap n p del k =
      defect del * (2 * tail n p - spike k (mass n p del) (root p) +
        spike k (mass n p del) 0) := by
  cases del
  · simp [factor,gap,defect] <;> grind
  · simp only [factor,defect,↓reduceIte,Rat.one_mul]
    rw [Rat.mul_comm, gap_law (hd rfl)]

theorem scaled_core {n p i j : Nat} (del : Bool) (hp : 2 ≤ p) (hi : i < p) (hj : j < p) :
    scaled n p del i j =
    factor p del * (potential n p del j i - potential n p del j j) := by
  have h := core_diff (n := n) (k := j) del hp hi hj
  rw [time_diag,base_core hj] at h
  have c := congrArg (fun x : Rat => factor p del * x) h
  unfold scaled scale
  grind

theorem below_roles {n p i j : Nat} {del : Bool} (hp : 2 ≤ p)
    (hd : del = true → 4 ≤ p) (hij : i < j) (hj : j < root p) :
    scaled n p del j i = (if i = 0 then UZ n p del else UU n p del) ∧
    scaled n p del i j = (if i = 0 then ZU n p del else UU n p del) := by
  have hr := root_lt hp
  have hi : i < p := by omega
  have hjp : j < p := by omega
  have gi := scaled_gap (n := n) (k := i) hd
  have gj := scaled_gap (n := n) (k := j) hd
  rw [scaled_core del hp hjp hi,scaled_core del hp hi hjp]
  unfold UZ ZU UU potential rootBias zeroBias
  have ir : i ≠ root p := by omega
  have jr : j ≠ root p := by omega
  have jz : j ≠ 0 := by omega
  have ij : i ≠ j := by omega
  by_cases iz : i = 0
  · subst i
    simp only [spike, ir, jr, jz, Ne.symm ir, Ne.symm jr, Ne.symm jz,
      ↓reduceIte] at gi gj ⊢
    grind
  · simp only [spike, ir, jr, jz, Ne.symm ir, Ne.symm jr, Ne.symm jz,
      ij, Ne.symm ij, iz, Ne.symm iz, ↓reduceIte] at gi gj ⊢
    grind

theorem root_roles {n p i : Nat} {del : Bool} (hp : 2 ≤ p)
    (hd : del = true → 4 ≤ p) (hi : i < root p) :
    scaled n p del (root p) i = (if i = 0 then RZ n p del else RU n p del) ∧
    scaled n p del i (root p) = (if i = 0 then ZR n p del else UR n p del) := by
  have hr := root_lt hp
  have hip : i < p := by omega
  have gi := scaled_gap (n := n) (k := i) hd
  have gr := scaled_gap (n := n) (k := root p) hd
  rw [scaled_core del hp hr hip,scaled_core del hp hip hr]
  unfold RZ ZR RU UR UU potential rootBias zeroBias
  have ir : i ≠ root p := by omega
  have rz : root p ≠ 0 := by unfold root; omega
  by_cases iz : i = 0
  · subst i
    simp only [spike, rz, Ne.symm rz, ↓reduceIte] at gi gr ⊢
    grind
  · simp only [spike, ir, rz, Ne.symm ir, Ne.symm rz, iz, Ne.symm iz,
      ↓reduceIte] at gi gr ⊢
    grind

theorem incoming_core {n p : Nat} {del : Bool} (hp : 2 ≤ p)
    (hd : del = true → 4 ≤ p) :
    scale p del * incoming n p del (root p) =
      ZR n p del + ((p : Rat)-2)*UR n p del := by
  unfold incoming
  rw [← total_scalar]
  have eq : total (List.range (root p)) (fun i => scale p del * time n p del i (root p)) =
      total (List.range (root p)) (fun i => if i = 0 then ZR n p del else UR n p del) :=
    range_congr (fun _ hi => (root_roles hp hd hi).2)
  rw [eq, range_first (root_pos hp)]
  have cr := congrArg (fun i : Nat => (i : Rat)) (root_next hp)
  grind

theorem core_prefix {n p : Nat} {del : Bool} (hp : 2 ≤ p)
    (hd : del = true → 4 ≤ p) (j : Nat) (hj : j ≤ root p) (pos : 0 < j) :
    2 * scale p del * pairs (directed n p del) (List.range j) =
      ((j : Rat)-1) * ((j : Rat)-2) * UU n p del + 2*((j : Rat)-1)*UZ n p del := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : j = 0
    · subst j
      simp [pairs,total] <;> grind
    have a := ih (by omega) (by omega)
    have b : scale p del * total (List.range j) (fun i => directed n p del i j) =
        UZ n p del + ((j : Rat)-1)*UU n p del := by
      rw [← total_scalar]
      rw [← range_first (show 0 < j by omega) (UZ n p del) (UU n p del)]
      apply range_congr
      intro i hi
      unfold directed
      rw [ite_eq_left (show j < p by unfold root at hj; omega)]
      exact (below_roles hp hd hi (by omega)).1
    rw [pairs_range]
    clear ih
    grind

theorem core_sum {n p : Nat} {del : Bool} (hp : 2 ≤ p) (hd : del = true → 4 ≤ p) :
    2 * scale p del * pairs (directed n p del) (List.range p) =
      ((p : Rat)-2)*((p : Rat)-3)*UU n p del +
      2*((p : Rat)-2)*(UZ n p del + RU n p del) + 2*RZ n p del := by
  have a := core_prefix (n := n) hp hd (root p) (by omega) (root_pos hp)
  have b : scale p del *
      total (List.range (root p)) (fun i => directed n p del i (root p)) =
      RZ n p del + (((root p) : Rat)-1)*RU n p del := by
    rw [← total_scalar, ← range_first (root_pos hp) (RZ n p del) (RU n p del)]
    apply range_congr
    intro i hi
    unfold directed
    rw [ite_eq_left (root_lt hp)]
    exact (root_roles hp hd hi).1
  have s := pairs_range (root p) (directed n p del)
  rw [root_next hp] at s
  have cr := congrArg (fun i : Nat => (i : Rat)) (root_next hp)
  rw [s]
  grind

theorem outward_scaled {n p : Nat} {del : Bool} (hp : 2 ≤ p)
    (hn : p ≤ n) (hd : del = true → 4 ≤ p) :
    scale p del * (6 * outward n p del) =
      3 * (((p : Rat)-2)*((p : Rat)-3)*UU n p del +
        2*((p : Rat)-2)*(UZ n p del + RU n p del) + 2*RZ n p del) +
      6 * tail n p * (ZR n p del + ((p : Rat)-2)*UR n p del) +
      scale p del * bridge6 n (mass n p del) (tail n p) := by
  rw [outward_decomposition del hp hn, ← core_sum hp hd, ← incoming_core hp hd]
  grind

#print axioms root_roles
#print axioms below_roles
#print axioms outward_scaled
end Lollipop.Graph.PathHit

