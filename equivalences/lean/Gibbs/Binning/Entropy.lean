import Gibbs.Binning.Residuals
import Gibbs.Production.Rows

/-! # The price for all finite letters, including arbitrary quantum memory -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


open CkgGap

theorem packet_price (D : Energy μ) (P X : Op μ) :
    ∑ u ∈ B.points, matHsNorm (Regularization.row D (letter B D P u) X)^2 ≤
      ∫ v, matHsNorm (Regularization.row D (jump D P v) X)^2 := by
  let L := (rowMap D X).toContinuousLinearMap
  have k : Integrable (fun v => (error D P X v)ᴴ * error D P X v) := by
    simp_rw [error_cost]
    exact block_int _ _ _
  have e (u : ℝ) : Regularization.row D (letter B D P u) X =
      ∫ v in B.cell u, error D P X v :=
    (L.integral_comp_comm (jump_int D P).integrableOn).symm
  simp_rw [e]
  exact squared B (L.integrable_comp (jump_int D P)) k

variable {d : ℕ}
def cost (H : Sample d) (X : Op H.Space) :=
  ∑ k, ∑ u ∈ B.points, matHsNorm (Regularization.row H.energy
    (letter B H.energy (onsite H.sites k) u) X)^2

lemma bound (H : Sample d) (X : Op H.Space) :
    cost B H X ≤ Production.residuals H X :=
  sum_le_sum fun _ _ => packet_price B _ _ _

theorem complete (H : Sample d) {T : State κ} (p : T.Faithful)
    {ρ : State (H.Space × κ)} (q : ρ.Faithful) :
    π * (∑ i, ∑ j, cost B H (blockMap i j (ρ.eval sqrt))) ≤
      (Rows.loss * Rows.mass) * Production.rate (amplify H.sampler κ) (H.target.prod T) ρ :=
  le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => bound B H _) pi_pos.le)
      (Production.complete_rows H p q)

end Gibbs.Binning
