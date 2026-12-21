import JointAreaLaws.Plane.FirstPole
import JointAreaLaws.Plane.Continuant

/-! A Jacobi matrix with nearest-neighbor hopping a j · a (j+1).
The first and last sites have scale one. -/
noncomputable section
namespace JointAreaLaws.Plane
open Gibbs Matrix Real Finset
variable {n : ℕ} (a : ℕ → ℝ)

def forward (i j : Fin (n+1)) : ℂ :=
  if j.val = i.val+1 then (a i.val:ℂ)*(a j.val:ℂ) else 0

def jacobi (n : ℕ) (a : ℕ → ℝ) : Op (Fin (n+1)) :=
  Matrix.of fun i j => forward a i j + forward a j i

theorem jacobi_star (n : ℕ) : (jacobi n a).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,jacobi,of_apply,forward,Complex.star_def,map_add,
    apply_ite (starRingEnd ℂ),map_mul,map_zero,Complex.conj_ofReal,add_comm]

def hopping (n : ℕ) (a : ℕ → ℝ) := Energy.ofHermitian _ (jacobi_star a n)

@[simp] theorem hopping_mat : (hopping n a).mat = jacobi n a := Energy.ofHermitian_mat _ _

def extendVec (v : Fin (n+1) → ℂ) (j : ℕ) :=
  if h : j ≤ n then (a j:ℂ)*v ⟨j,Nat.lt_succ_of_le h⟩ else 0

@[simp] theorem ext_at (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    extendVec a v i.val = (a i.val:ℂ)*v i := dif_pos (Nat.le_of_lt_succ i.isLt)

theorem jacobi_apply (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (jacobi n a *ᵥ v) i = (a i.val:ℂ)*(extendVec a v (i.val+1) +
      (if i.val = 0 then 0 else extendVec a v (i.val-1))) := by
  simp only [mulVec,dotProduct,jacobi,of_apply,add_mul,sum_add_distrib,mul_add]
  congr 1
  · by_cases h : i.val+1 ≤ n
    · let j : Fin (n+1) := ⟨_,Nat.lt_succ_of_le h⟩
      have hj : j.val = i.val+1 := rfl
      rw [sum_eq_single j,← hj,ext_at,forward,if_pos hj,mul_assoc]
      · intro k _ hk; rw [forward,if_neg (by omega),zero_mul]
      · simp
    rw [extendVec,dif_neg h,mul_zero]
    exact sum_eq_zero fun j _ => by rw [forward,if_neg (by omega),zero_mul]
  · by_cases h : i.val = 0
    · rw [if_pos h,mul_zero]
      exact sum_eq_zero fun j _ => by rw [forward,if_neg (by omega),zero_mul]
    let j : Fin (n+1) := ⟨i.val-1,by omega⟩
    have hj : j.val = i.val-1 := rfl
    rw [if_neg h,sum_eq_single j,← hj,ext_at,forward,if_pos (by omega)]
    · ring
    · intro k _ hk; rw [forward,if_neg (by omega),zero_mul]
    · simp

def scaled (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :=
  extendVec a (n := n) (fun i => kernel (hopping n a) (pole r) i 0)

theorem column_eq {r : ℝ} (hr : r ≠ 0) (j : ℕ) (hj : j ≤ n) :
    (a j:ℂ)*(scaled n a r (j+1) + if j = 0 then 0 else scaled n a r (j-1)) =
    (if j = 0 then 1 else 0) + Complex.I*r*
      kernel (hopping n a) (pole r) ⟨j,Nat.lt_succ_of_le hj⟩ 0 := by
  have he := green (hopping n a) hr ⟨j,Nat.lt_succ_of_le hj⟩ 0
  rw [hopping_mat,jacobi_apply] at he
  simpa only [Fin.ext_iff,Fin.val_zero] using he

theorem scaled_start {r : ℝ} (hr : r ≠ 0) (ha : a 0 = 1) :
    scaled n a r 1 - Complex.I*r * scaled n a r 0 = 1 := by
  have h := column_eq (n := n) a hr 0 (Nat.zero_le _)
  rw [ha,Complex.ofReal_one,one_mul,if_pos rfl,add_zero,if_pos rfl] at h
  have e : scaled n a r 0 = kernel (hopping n a) (pole r) 0 0 := by
    rw [scaled,extendVec,dif_pos (Nat.zero_le _),ha,Complex.ofReal_one,one_mul]
    rfl
  rw [h,e];exact add_sub_cancel_right 1 (Complex.I*r*kernel (hopping n a) (pole r) 0 0)

theorem scaled_step {r : ℝ} (hr : r ≠ 0) (ha : ∀ j, 0 < a j) (j : ℕ) (hj : j < n) :
    scaled n a r (j+2) =
      Complex.I * r / (a (j+1):ℂ)^2 * scaled n a r (j+1) - scaled n a r j := by
  have h := column_eq (n := n) a hr (j+1) hj
  rw [if_neg (by omega),Nat.add_sub_cancel,if_neg (by omega),zero_add] at h
  have he : scaled n a r (j+1) =
      (a (j+1):ℂ)*kernel (hopping n a) (pole r) ⟨j+1,Nat.succ_lt_succ hj⟩ 0 := dif_pos hj
  rw [he]
  have ht := Complex.ofReal_ne_zero.mpr (ha (j+1)).ne'
  field_simp
  linear_combination h

theorem kernel_bound (ha : ∀ j, 0 < a j) (ha₀ : a 0 = 1) (haₙ : a n = 1)
    {k : ℕ} (hn : n = 4*k+1) {r : ℝ} (hr : r ≠ 0) :
    exp (-(∑ j ∈ range (n+1), |r| / a j ^ 2)) ≤
      (kernel (hopping n a) (pole r) (Fin.last n) 0).re := by
  let θ := if 0 < r then Complex.I else -Complex.I
  have ht : θ^2 = -1 := by unfold θ; split <;> simp [Complex.I_sq]
  have hθ (j : ℕ) :
      θ * ((|r| / a j^2 : ℝ):ℂ) = Complex.I * r / (a j:ℂ)^2 := by
    rcases lt_or_gt_of_ne hr with he|he
    · rw [abs_of_neg he,show θ = -Complex.I from if_neg he.not_gt]
      push_cast;ring
    rw [abs_of_pos he,show θ = Complex.I from if_pos he];push_cast;ring
  have h₀ : scaled n a r 1 - θ * ((|r|/a 0^2:ℝ):ℂ) * scaled n a r 0 = 1 := by
    rw [hθ,ha₀,Complex.ofReal_one,one_pow,div_one];exact scaled_start a hr ha₀
  have h₁ : scaled n a r n = kernel (hopping n a) (pole r) (Fin.last n) 0 := by
    rw [scaled,extendVec,dif_pos le_rfl,haₙ,Complex.ofReal_one,one_mul]
    rfl
  rw [← h₁]
  refine end_transfer (u := fun j => |r| / a j^2) ht (fun j =>
    div_pos (abs_pos.mpr hr) (pow_pos (ha j) _)) h₀ hn (fun j hj => ?_) ?_
  · rw [hθ];exact scaled_step a hr ha j hj
  rw [scaled,extendVec,dif_neg (by omega)]

end JointAreaLaws.Plane
