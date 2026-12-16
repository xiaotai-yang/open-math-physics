import Gibbs.Averaging.Resolvent

/-! # Changing the Hamiltonian in a single resolvent -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Averaging
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {L : Generator μ}
  {a b c x y δ ε T r : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma shift (g : B - ham T H B = A) (t : U.IsHermitian)
    (e : Y - ham T U Y = X) :
    ‖B-Y‖ ≤ ‖A-X‖ + ‖ham T H B - ham T U B‖ := by
  have m : B - ham T U B = A + (ham T H B - ham T U B) := by rw [←g]; abel
  apply (distance t m e).trans
  rw [add_sub_right_comm]
  exact norm_add_le _ _

lemma mapped (g : X - ham T U X = Y)
    (f : Op μ →⋆ₐ[ℂ] Op κ) :
    f X - ham T (f U) (f X) = f Y := by
  rw [←ham_embed,←map_sub,g]

end Gibbs.Averaging
