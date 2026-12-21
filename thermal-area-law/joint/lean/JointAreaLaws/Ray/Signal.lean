import JointAreaLaws.Ray.Continuation

/-! The same Gibbs state has a detectable signal at every fourth interior site. The extra polynomial factor in temperature will be absorbed at large distances. -/
noncomputable section
namespace JointAreaLaws.Ray
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {t r : ℝ} {n j m k : ℕ}

def phase (r : ℝ) := if 0 < r then Complex.I else -Complex.I
def density (n : ℕ) (t r : ℝ) (j : ℕ) := |r| / profile n t j ^ 2

theorem column (ht : 0 < t) (n : ℕ) (hr : r ≠ 0) :
    Column n (density n t r) (phase r) (scaled n (profile n t) r) := by
  let a := profile n t
  have hθ (j : ℕ) : phase r * (density n t r j:ℂ) =
      Complex.I * r / (a j:ℂ)^2 := by
    unfold density a phase
    rcases lt_or_gt_of_ne hr with he|he
    · rw [abs_of_neg he,if_neg he.not_gt];push_cast;ring
    rw [abs_of_pos he,if_pos he];push_cast;ring
  have ha₀ : a 0 = 1 := if_pos (Or.inl (by decide))
  constructor
  · unfold phase;split <;> simp [Complex.I_sq]
  · exact fun j => div_pos (abs_pos.mpr hr) (pow_pos (profile_pos n ht j) _)
  · rw [hθ,ha₀,Complex.ofReal_one,one_pow,div_one];exact scaled_start a hr ha₀
  · intro j hj;rw [hθ];exact scaled_step a hr (profile_pos _ ht) j hj
  rw [scaled,extendVec,dif_neg (by omega)]

theorem kernel_real (ht : 0 < t) (hr : r ≠ 0) (hj : j < n) (hk : j = 4*k+1) :
    weight (phase r) (scaled n (profile n t) r) j =
      profile n t j * (kernel (hopping n (profile n t)) (pole r) ⟨j,by omega⟩ 0).re := by
  rw [(column ht n hr).phase_at hk,scaled,extendVec,dif_pos hj.le]
  simp

theorem sign (ht : 0 < t) (hr : r ≠ 0) (hj : j < n) (hk : j = 4*k+1) :
    0 ≤ (kernel (hopping n (profile n t)) (pole r) ⟨j,by omega⟩ 0).re := by
  have hv := (column ht n hr).nonneg (j := j) (by omega)
  rw [kernel_real ht hr hj hk] at hv
  exact nonneg_of_mul_nonneg_right hv (profile_pos _ ht _)

theorem prefix_mass (ht : 1 ≤ t) (hj : j < n) :
    ∑ i ∈ range (j+1),density n t (-π) i ≤ 3*π + j*π/t := by
  apply le_trans _ (sum_profile j (zero_lt_one.trans_le ht))
  apply sum_le_sum
  intro i hi
  have hv := mem_range.mp hi
  have he : profile j t i ≤ profile n t i := by
    unfold profile;split_ifs <;> first | exact le_rfl | exact one_le_sqrt.mpr ht | omega
  have hh := profile_pos j (zero_lt_one.trans_le ht) i
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hh.le he 2)

theorem scale_high (ht : 1 ≤ t) (n i : ℕ) : profile n t i ≤ t := by
  unfold profile;split
  · exact ht
  exact sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

theorem inverse (ht : 1 ≤ t) (n i : ℕ) : 1+(density n t (-π) i)⁻¹ ≤ 2*t := by
  have he : profile n t i ^ 2 ≤ t := by
    unfold profile;split
    · simpa
    rw [sq_sqrt (by linarith)]
  rw [density,abs_neg,abs_of_pos pi_pos,inv_div]
  linarith [div_le_self (sq_nonneg (profile n t i)) (by linarith [one_le_pi_div_two] : 1 ≤ π)]

def floorSignal (j : ℕ) (t : ℝ) := signal j t / (2*t^2)
theorem floor_pos (j : ℕ) (ht : 0 < t) : 0 < floorSignal j t :=
  div_pos (signal_pos ..) (by positivity)

theorem pole_lower (ht : 1 ≤ t) (hj : j < n) (hk : j = 4*k+1) :
    floorSignal j t ≤ (kernel (hopping n (profile n t)) (pole (-π)) ⟨j,by omega⟩ 0).re := by
  have ht₀ := zero_lt_one.trans_le ht
  have hr := neg_ne_zero.mpr pi_ne_zero
  have h := (column ht₀ n hr).lower hj
  rw [kernel_real ht₀ hr hj hk] at h
  have hd := (column ht₀ n hr).positive (j+1)
  rw [div_le_iff₀ (by positivity)] at h
  have h₁ := sign ht₀ hr hj hk
  have h₂ := profile_pos n ht₀ j
  unfold floorSignal
  rw [div_le_iff₀ (by positivity)]
  apply (exp_le_exp.mpr (neg_le_neg (prefix_mass ht hj))).trans
  apply h.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (scale_high ht n j) h₁)
    (inverse ht n _) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem signal_bound (ht : 1 ≤ t) (hj : j < n) (hk : j = 4*k+1) :
    floorSignal j t ≤
      -(kernel (hopping n (profile n t)) (fun x => (fermion x:ℂ)) ⟨j,by omega⟩ 0).re := by
  have ht₀ := zero_lt_one.trans_le ht
  have h := first_pole (hopping n (profile n t)) ⟨j,by omega⟩ 0
    (by simp [Fin.ext_iff,hk]) (fun _ hr => sign ht₀ hr hj hk)
  linarith [pole_lower ht hj hk,floor_pos j ht₀]

theorem observe (ht : 1 ≤ t) (hj : j < m) (hk : j = 4*k) :
    floorSignal (j+1) t ≤
      -((lead m t).gibbs.mean ((cliff m).wave (⟨j,hj.le.trans_lt (Nat.lt_succ_self _)⟩ : Fin (m+1)).succ *
        (cliff m).wave 0)).re := by
  let a := profile (m+1) t
  have h (i) := (cliff m).energy_step a i
  have e : (lead m t).mat = (cliff m).energy a := model_eq _ _
  simp_rw [← e] at h
  rw [mode_correlation (lead m t) (hopping (m+1) a) (cliff m).wave _ _ h (cliff m).anti_zero]
  exact signal_bound ht (Nat.succ_lt_succ hj) (congrArg Nat.succ hk)


end JointAreaLaws.Ray
