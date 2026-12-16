import Gibbs.Ordered.Coordinates

/-! # Both averaging measures absorb the time weight exp(π|t|) -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

open Set

lemma edge_tilt {r : ℝ} (h : |r| ≤ π) :
    Integrable (fun z => CKG.weight z * exp (r*clock z)) onUnit := by
  have b : 0 < (coord r 0).re ∧ 0 < (1-coord r 0).re := by
    rw [Complex.sub_re,Complex.one_re,coord_re]
    obtain ⟨p,q⟩ := abs_le.mp h
    have z : (0:ℝ) < 4 * π := by positivity
    have u : -1/2 < r/(4*π) := (lt_div_iff₀ z).mpr (by linarith [pi_pos])
    have v : r/(4*π) < 1/2 := (div_lt_iff₀ z).mpr (by linarith [pi_pos])
    constructor <;> linarith
  have v : IntegrableOn (betaTerm (coord r 0)) (Ioo (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent b.1 b.2)
  have u : Integrable (tilt r 0) onUnit :=
    IntegrableOn.congr_fun (v.const_mul ((2*π : ℝ) : ℂ)⁻¹)
      (fun z hz => (beta_phase r 0 z hz).symm) measurableSet_Ioo
  simpa only [tilt_norm] using u.norm

def majorant (z : ℝ) := CKG.weight z * exp (π*clock z) + CKG.weight z * exp (-π*clock z) +
  2*π*CKG.weight z

lemma majorant_integrable : Integrable majorant onUnit := by
  have p := edge_tilt (r := π) (by rw [abs_of_pos pi_pos])
  have q := edge_tilt (r := -π) (by rw [abs_neg,abs_of_pos pi_pos])
  have w : Integrable CKG.weight onUnit := by simpa using edge_tilt (r := 0) (by simp [pi_pos.le])
  exact (p.add q).add (w.const_mul _)

lemma clock_bound (z : ℝ) : CKG.weight z * exp (π*|clock z|) ≤ majorant z := by
  unfold majorant
  have h := CKG.weight_pos z
  rcases le_total 0 (clock z) with j|j
  · rw [abs_of_nonneg j]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_nonpos j,mul_neg,←neg_mul]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma logistic_bound (z : ℝ) (k : z ∈ Ioo (0:ℝ) 1) :
    exp (π*|logistic z|) ≤ majorant z := by
  apply le_trans _ (le_add_of_nonneg_left (by
    have := CKG.weight_pos z
    positivity : 0 ≤ CKG.weight z * exp (π*clock z)+CKG.weight z * exp (-π*clock z)))
  have a := log_nonpos k.1.le k.2.le
  have b := log_nonpos (sub_pos.mpr k.2).le (sub_le_self 1 k.1.le)
  rw [CKG.weight,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,exp_le_exp,
    logistic,clock,abs_mul,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_pos (show 0 < 4*π by positivity)]
  have e : π*(2*(|log z-log (1-z)|/(4*π))) = |log z-log (1-z)|/2 := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by norm_num)

end Ordered
end Gibbs
