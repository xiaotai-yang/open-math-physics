import Gibbs.Purity.Gentle

/-! # One-sided estimates for effects imply trace distance bounds -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
open Contraction
variable {ρ σ : State μ} {δ : ℝ}

lemma complement {Y : Op μ} (h : Effect Y) : Effect (1-Y) := by
  have r := smaller h.1 h.2
  exact ⟨r,from_positive r (by rw [sub_sub_cancel];exact h.1)⟩

lemma deviation (h : ∀ A, Effect A → (ρ.mean A).re ≤ (σ.mean A).re + δ)
    {Y : Op μ} (y : Effect Y) : ‖ρ.mean Y-σ.mean Y‖ ≤ δ := by
  have a := h _ (complement y)
  rw [State.mean_diff,State.mean_diff,State.mean_one,State.mean_one,Complex.sub_re,Complex.sub_re] at a
  have b (ω : State μ) : ω.mean Y = ((ω.mean Y).re:ℂ) :=
    Complex.ext rfl ((Complex.nonneg_iff.mp (ω.mean_nonneg y.1)).2.symm)
  rw [b ρ,b σ,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith [h _ y]⟩

lemma effect_tests (h : ∀ A, Effect A → (ρ.mean A).re ≤ (σ.mean A).re + δ) :
    Within ρ σ (2*δ) := by
  apply distance_tests
  intro V v n
  obtain ⟨P,N,_,p,q,_,_,rfl,_⟩ := Contraction.split v n
  rw [State.mean_diff,State.mean_diff,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (deviation h p) (deviation h q))

end Purity
end Gibbs
