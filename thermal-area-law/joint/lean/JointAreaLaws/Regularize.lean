import JointAreaLaws.Slope

/-! Approximation by a strictly positive state. Depolarization commutes
with every physical reduction, so entropy continuity of the three marginals
can be used directly without differentiating a singular logarithm. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Filter Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def mix (ρ : State ι) (n : ℕ) : Op ι :=
  (((1-((n:ℝ)+2)⁻¹:ℝ):ℂ) • ρ.mat) +
    (((((n:ℝ)+2)⁻¹ / (Fintype.card ι:ℝ)):ℝ):ℂ) • (1:Op ι)

theorem mix_pd (ρ : State ι) (n : ℕ) : (mix ρ n).PosDef := by
  have h : (0:ℝ) < 1-((n:ℝ)+2)⁻¹ := by rw [sub_pos,inv_lt_one_iff₀]; right; linarith
  unfold mix
  rw [add_comm]
  exact (posDef_smul_real PosDef.one (by positivity)).add_posSemidef
    (posSemidef_smul_nonneg ρ.psd h.le)

theorem mix_trace (ρ : State ι) (n : ℕ) : (mix ρ n).trace = 1 := by
  rw [mix,trace_add,trace_smul,trace_smul,ρ.trace_mat,trace_one,smul_eq_mul,smul_eq_mul]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity),mul_one,sub_add_cancel]

def regular (ρ : State ι) (n : ℕ) : State ι :=
  State.ofMatrix _ (mix_pd ρ n).posSemidef (mix_trace ρ n)

@[simp] theorem regular_mat (ρ : State ι) (n : ℕ) : (regular ρ n).mat = mix ρ n :=
  State.ofMatrix_mat _ _ _

theorem regular_pd (ρ : State ι) (n : ℕ) : (regular ρ n).mat.PosDef := by
  rw [regular_mat]; exact mix_pd _ _

theorem regular_entropy (ρ : State ι) :
    Tendsto (fun n => S (regular ρ n)) atTop (𝓝 (S ρ)) := by
  rw [S_eq_vn ρ]
  exact (tendsto_vnEntropy_mix_id ρ.psd).congr fun n =>
    (S_vn_of_mat _ _ (regular_mat _ _)).symm

theorem regular_mean (ρ : State ι) (X : Op ι) :
    Tendsto (fun n => ((regular ρ n).mean X).re) atTop (𝓝 (ρ.mean X).re) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun t : ℝ =>
      trace ((((1-t:ℝ):ℂ) • ρ.mat + ((t / (Fintype.card ι:ℝ):ℝ):ℂ) • (1:Op ι))*X)) := by
    apply Continuous.matrix_trace
    fun_prop
  have he := (Complex.continuous_re.comp hc).continuousAt.tendsto.comp h
  simpa [Function.comp_def,State.mean,mix] using he

namespace Box
variable {D d : ℕ} (Λ : Box D d)

theorem reduce_regular (ρ : State Λ.Config) (A : Λ.Region) (n : ℕ) :
    (Λ.reduce (regular ρ n) A).mat = (regular (Λ.reduce ρ A) n).mat := by
  have hc : Fintype.card Λ.Config = Fintype.card (Λ.Basis A) * Fintype.card (Λ.Basis Aᶜ) :=
    (Fintype.card_congr (Λ.split A)).symm.trans (Fintype.card_prod _ _)
  rw [reduce,left_mat,onCut,State.relabel_mat, regular_mat,regular_mat,mix,mix,
    reduce,left_mat,onCut,State.relabel_mat,submatrix_add]
  simp only [Pi.add_apply,submatrix_smul, Pi.smul_apply]
  rw [matPtrace2_add,submatrix_one_equiv,
    matPtrace2_smul,matPtrace2_smul,matPtrace2_one,smul_smul,hc]
  congr 2
  push_cast
  field_simp

theorem region_limit (ρ : State Λ.Config) (A : Λ.Region) :
    Tendsto (fun n => Λ.regionEntropy (regular ρ n) A) atTop (𝓝 (Λ.regionEntropy ρ A)) :=
  (regular_entropy (Λ.reduce ρ A)).congr fun n => S_congr (Λ.reduce_regular ρ A n).symm

theorem slope_limit (ρ σ : State Λ.Config) (A C : Λ.Region) :
    Tendsto (fun n => Λ.cmi (regular ρ n) A C - (regular ρ n).entropy σ) atTop
      (𝓝 (Λ.cmi ρ A C - ρ.entropy σ)) := by
  have he (τ : State Λ.Config) : Λ.cmi τ A C - τ.entropy σ =
      Λ.regionEntropy τ Cᶜ + Λ.regionEntropy τ Aᶜ - Λ.regionEntropy τ (A ∪ C)ᶜ +
        (τ.mean (σ.eval log)).re := by
    rw [cmi,State.entropy,State.mean_diff,Complex.sub_re,State.log_self,S]
    ring
  simp only [he]
  exact (((Λ.region_limit ρ _).add (Λ.region_limit ρ _)).sub
    (Λ.region_limit ρ _)).add (regular_mean ρ _)

end Box
end JointAreaLaws
