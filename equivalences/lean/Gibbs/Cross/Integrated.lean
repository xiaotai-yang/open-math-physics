import Gibbs.Cross.Square

/-! # Integrating the scalar estimate in both variables -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}
variable {I : Region d} {φ : Op (Bits M.sites) →L[ℂ] ℂ}
variable {ω : Op (Bits S × Bits S) →L[ℂ] ℂ}

def moment (r : ℝ) := (∫ u, envelopeR r u) * ∫ t, envelopeT t

lemma moment_nonneg (r : ℝ) : 0 ≤ moment r :=
  mul_nonneg (integral_nonneg (envelopeR_nonneg r)) (integral_nonneg envelopeT_nonneg)

lemma scalar_integral {f : ℝ → Op μ} (L : Op μ →L[ℂ] ℂ) (i : Integrable f)
    {g : ℝ → ℝ} (l : Integrable g) (p : ∀ x, ‖L (f x)‖ ≤ a * g x) :
    ‖L (∫ x, f x)‖ ≤ a * ∫ x, g x := by
  rw [←L.integral_comp_comm i,←integral_const_mul]
  exact norm_integral_le_of_norm_le (l.const_mul _) (ae_of_all _ p)

lemma integrated (L : Op (μ × μ) →L[ℂ] ℂ) (g : 0 ≤ a) (w : 0 < r)
    (o : ∀ t u, ‖L (block D.freq (channel D P) t u)‖ ≤ a * exp |t| * envelopeR r u) :
    ‖L (seed D P)‖ ≤ a * moment r := by
  unfold moment
  rw [←mul_assoc]
  apply scalar_integral L (weighted_int _ _) envelopeT_int
  intro t
  rw [Parent.weighted,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Rows.density_pos _).le]
  have z := scalar_integral L (block_int _ _ t) (envelopeR_int w) (o t)
  refine (mul_le_mul_of_nonneg_left z (Rows.density_pos _).le).trans ?_
  rw [show Rows.density t * (a * exp |t| * (∫ u, envelopeR r u)) =
    a * (∫ u, envelopeR r u) * (Rows.density t * exp |t|) by ring]
  exact mul_le_mul_of_nonneg_left (Parent.density_le t)
    (mul_nonneg g (integral_nonneg (envelopeR_nonneg r)))

end Gibbs.Cross
