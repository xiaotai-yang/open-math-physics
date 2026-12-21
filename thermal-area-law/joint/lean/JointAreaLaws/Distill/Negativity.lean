import JointAreaLaws.Distill.Powers
import JointAreaLaws.Reflected

/-! Both bounds for logarithmic negativity. The converse is applied
to each finite protocol. The upper estimate expands the square root
of the state in its actual operator Schmidt decomposition. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Matrix Gibbs CkgGap
open scoped Kronecker ENNReal
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def EN (ρ : State (A × B)) : ℝ := log (trNorm (pt ρ.mat))

theorem nuclear_sum {X : Type} (s : Finset X) (f : X → Op A) :
    trNorm (∑ i ∈ s,f i) ≤ ∑ i ∈ s,trNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,(trNorm_eq_zero_iff _).mpr rfl,le_refl]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (trNorm_add_le _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq A] in
theorem hs_transpose (M : Op A) : matHsNorm Mᵀ = matHsNorm M := by
  rw [matHsNorm,matHsNorm,matHsNormSq_eq_sum,matHsNormSq_eq_sum,sum_comm]
  rfl

theorem nuclear_kron (L : Op A) (R : Op B) :
    trNorm (L ⊗ₖ R) = trNorm L * trNorm R := by
  simpa only [sx_one] using sx_kron_pos (by norm_num : (0:ℝ) < 1) L R

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem pt_sum {X : Type} (s : Finset X) (f : X → Op (A × B)) :
    pt (∑ i ∈ s,f i) = ∑ i ∈ s,pt (f i) := by
  ext x y; simp [pt,Matrix.sum_apply]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem pt_kron (L : Op A) (R : Op B) : pt (L ⊗ₖ R) = Lᵀ ⊗ₖ R := rfl

theorem term_bound (L M : Op A) (P Q : Op B) :
    trNorm (pt ((L ⊗ₖ P) * (M ⊗ₖ Q))) ≤
      matHsNorm L * matHsNorm P * (matHsNorm M * matHsNorm Q) := by
  rw [← mul_kronecker_mul,pt_kron,nuclear_kron,transpose_mul]
  refine (mul_le_mul (trNorm_mul_le_hsNorm_mul_hsNorm _ _)
    (trNorm_mul_le_hsNorm_mul_hsNorm _ _) (trNorm_nonneg _) (by unfold matHsNorm;positivity)).trans_eq ?_
  rw [hs_transpose,hs_transpose]
  ring

theorem pt_root (ρ : State (A × B)) :
    trNorm (pt ρ.mat) ≤ projective 2 (ρ.eval sqrt) ^ 2 := by
  obtain ⟨ι,inst,L,R,h,he⟩ := schmidt_mem_costs (ρ.eval sqrt)
  rw [projective_two,he,← root_sq ρ,h,sq,Matrix.sum_mul,pt_sum,sum_mul]
  refine (nuclear_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.mul_sum,pt_sum,mul_sum]
  simp only [schattenNorm_two]
  exact (nuclear_sum _ _).trans (sum_le_sum fun j _ => term_bound _ _ _ _)

variable [Nonempty A] [Nonempty B]

theorem EN_le_reflected (ρ : State (A × B)) : EN ρ ≤ reflected ρ := by
  have hl := log_le_log (zero_lt_one.trans_le (transpose_one ρ)) (pt_root ρ)
  rw [log_pow,Nat.cast_ofNat] at hl
  rw [reflected_eq];exact hl

theorem Achieves.le_EN {ρ : State (A × B)} {r : ℝ} (hr : Achieves ρ.mat r) : r ≤ EN ρ := by
  let d := trNorm (pt ρ.mat)
  have hd : 0 < d := zero_lt_one.trans_le (transpose_one ρ)
  change r ≤ log d
  by_contra! hx
  obtain ⟨N,hN⟩ := hr (1/2) (by norm_num)
  obtain ⟨T,hT⟩ := exists_nat_gt (log 2/(r-log d))
  let n := max T N
  have hn : log 2 < n*(r-log d) := (div_lt_iff₀ (sub_pos.mpr hx)).mp
    (hT.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
  obtain ⟨k,hk,h⟩ := hN n (le_max_right _ _)
  have hp : (2:ℝ)^k*(1-1/2) ≤ d^n := h.bound
  have hh := log_le_log (by positivity) (show (2:ℝ)^k ≤ 2*d^n by linarith)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at hh
  linarith

theorem ED_le_EN (ρ : State (A × B)) : ED ρ ≤ ENNReal.ofReal (EN ρ) :=
  iSup_le fun _ => iSup_le fun h => ENNReal.ofReal_le_ofReal (Achieves.le_EN h)

end JointAreaLaws.Distill
