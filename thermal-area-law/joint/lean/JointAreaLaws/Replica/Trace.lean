import JointAreaLaws.Replica.Generator

/-! Alternating traces at complex temperature. The sharp estimate is uniform in the number of time steps and passes to the true exponential. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Filter
open scoped Topology ComplexOrder MatrixOrder

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]
  {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

def moment (M : Op X) (z : ℂ) : ℂ := trace (NormedSpace.exp ((-z) • M))
def characteristic (F : Perm I → Op X) (z : ℂ) := alt (fun σ => moment (F σ) z)

theorem moment_eq (E : Energy X) (z : ℂ) :
    moment E.mat z = ∑ i,Complex.exp (-z * E.E i) := by
  change trace (heat E z) = _
  rw [heat_spectral,Matrix.trace_mul_cycle,E.star_mul_U,one_mul,trace_diagonal]

theorem char_diff (F : Perm I → Op X) (hh : ∀ σ,(F σ).IsHermitian) :
    Differentiable ℂ (characteristic F) := by
  unfold characteristic alt
  refine Differentiable.fun_sum fun σ _ => (differentiable_const _).mul ?_
  have he := (heat_entire (Energy.ofHermitian (F σ) (hh σ))).trace
  simp only [heat,Energy.ofHermitian_mat] at he
  exact he

theorem moment_le {M : Op X} (hh : M.IsHermitian) (hm : 0 ≤ M) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖moment M z‖ ≤ Fintype.card X := by
  let E := Energy.ofHermitian _ hh
  have he : E.mat = M := Energy.ofHermitian_mat _ _
  rw [← he,moment_eq]
  have hb (i) (_ : i ∈ univ) : ‖Complex.exp (-z*E.E i)‖ ≤ 1 := by
    have ht := energy_lower E 0 (by simpa only [add_zero,he] using hm) i
    rw [norm_zero,neg_zero] at ht
    rw [Complex.norm_exp,exp_le_one_iff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.neg_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht
  exact (norm_sum_le _ _).trans ((sum_le_sum hb).trans_eq (by simp))

variable [Nonempty I]

theorem factorial_small (I : Type) [Fintype I] [DecidableEq I] :
    (Fintype.card (Perm I):ℝ) ≤ (Fintype.card I:ℝ)^Fintype.card I := by
  have hu : Function.Injective (fun σ : Perm I => (σ : I → I)) := fun _ _ h => Equiv.ext (congrFun h)
  have hh := Fintype.card_le_of_injective _ hu
  rw [Fintype.card_fun] at hh
  exact_mod_cast hh

omit [Nonempty I] in
theorem characteristic_bound (F : Perm I → Op (I → X)) (hh : ∀ σ,(F σ).IsHermitian)
    (hm : ∀ σ,0 ≤ F σ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖characteristic F z‖ ≤ (Fintype.card I:ℝ)^Fintype.card I * (Fintype.card X:ℝ)^Fintype.card I := by
  have he (σ) (_ : σ ∈ univ) :
      ‖sign σ * moment (F σ) z‖ ≤ (Fintype.card (I → X):ℝ) := by
    rw [norm_mul,sign_norm,one_mul];exact moment_le (hh σ) (hm σ) hz
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (factorial_small I) (by positivity)

variable [Nonempty X] [Nonempty Y] [∀ i,Nonempty (W i)] {b : ℝ}

theorem sharp (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Energy (X × Y)) {M : Op (Space X Y W)}
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (h : 0 ≤ leftOp _ (Layer W) H.mat + M)
    {j : ℕ} (hk : k = j+1) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖characteristic (I := I) (generator H M) z‖ ≤
      ((Fintype.card (Space X Y W):ℝ)*exp (2*‖z‖*b)/√(Fintype.card I:ℝ)^j)^Fintype.card I := by
  obtain ⟨F,h0,hd,hf⟩ := build H M I hs hc h z hz
  have ht (σ : Perm I) := product_formula (F := fun t => F t σ) (h0 σ) (hd σ)
  have he : Tendsto (fun n : ℕ => alt (fun σ : Perm I => trace ((F (n:ℝ)⁻¹ σ)^n)))
      atTop (𝓝 (characteristic (I := I) (generator H M) z)) := by
    unfold characteristic alt moment
    apply tendsto_finset_sum
    intro σ _
    exact tendsto_const_nhds.mul ((continuous_id.matrix_trace.tendsto _).comp (ht σ))
  apply le_of_tendsto he.norm
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (Closed.iterate n hn (hf n hn)).bound hk


end JointAreaLaws.Replica
