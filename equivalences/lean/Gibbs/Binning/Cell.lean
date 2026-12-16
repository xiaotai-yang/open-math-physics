import Gibbs.Binning.Jensen
import Gibbs.Binning.Comparison
import Gibbs.Binning.Kernel

/-! # The packed rows are dominated by the full physical Gram matrix -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


lemma cell_sub (u : ℝ) : B.cell u ⊆ Set.Icc (u-1/2) (u+1/2) := by
  intro v h
  obtain ⟨l,g⟩ := abs_le.mp (B.short h)
  exact ⟨by linarith,by linarith⟩

lemma volume_finite (u : ℝ) : volume (B.cell u) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono (cell_sub B u))

lemma volume_le (u : ℝ) : volume.real (B.cell u) ≤ 1 := by
  apply (measureReal_mono (cell_sub B u) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans
  rw [Real.volume_real_Icc]
  exact max_le (by linarith) zero_le_one

theorem dominate (D : Energy μ) (P : Op μ) :
    (∑ u ∈ B.points, (packet B D P u)ᴴ * packet B D P u) ≤ GramLine.jumpGram D P :=
  bessel B (row_int _ _) (block_int _ _ _) (volume_finite B) (volume_le B)

end Gibbs.Binning
