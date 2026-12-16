import Gibbs.Response.Segment

/-! # The pressure terms cancel without differentiating the partition function -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]

variable {L : ℝ → Energy μ}

lemma Segment.charge (p : Segment L A W t) (σ : State μ) :
    t*((σ.mean A).re - ((L t).gibbs.mean A).re) ≤ σ.entropy (L 0).gibbs := by
  have i := (L t).entropy_difference (L 0) σ
  have j := (L t).entropy_gibbs (L 0)
  rw [p.line,sub_zero,State.mean_smul,Complex.re_ofReal_mul] at i j
  linarith only [i,j,σ.entropy_nonneg _ (L t).faithful,
    (L t).gibbs.entropy_nonneg _ (L 0).faithful]

theorem Segment.compare (p : Segment L A W t) (σ : State μ) :
    (σ.mean A).re - ((L 0).gibbs.mean A).re ≤ σ.entropy (L 0).gibbs / t + 4*t*W := by
  have i := (le_div_iff₀' p.pos).mpr (p.charge σ)
  have j := (Complex.re_le_norm _).trans p.increase
  rw [Complex.sub_re] at j
  linarith

end Gibbs.Response
