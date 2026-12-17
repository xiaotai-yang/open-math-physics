import Magnets.Twin.Signal

/-! # Passing from variational estimates on centered matrices to the CKG gap -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

open CKG

lemma normal_quarter (D : Energy μ) (A : Op μ) :
    D.quarter ((matHsNorm (D.quarter A):ℂ)⁻¹ • A) = normal (D.quarter A) := by
  rw [normal,Energy.quarter,Matrix.mul_smul,Matrix.smul_mul]
  rfl

lemma gap_test (p : ∀ M : Op (Bits Λ), matHsNorm M = 1 →
    Rows.pairing (psi H) M = 0 → a ≤ Rows.patch H Λ M) :
    GapAt (generator H (onsite Λ)) H.gibbs a := by
  intro O z o h l
  let M := normal (H.quarter O)
  have y : H.quarter O ≠ 0 := by
    intro e
    apply o
    rw [← H.quarter_inverse O,e,mul_zero,zero_mul]
  have m : matHsNorm M = 1 := normal_unit (hs_pos y)
  let c := (matHsNorm (H.quarter O):ℂ)⁻¹
  have g : generator H (onsite Λ) (c • O) = -z • (c • O) := by
    rw [map_smul,l,smul_comm]
  have k := Rows.eigen_energy H (onsite Λ) (onsite_hermitian Λ) _ g
  rw [show H.quarter (c • O) = M from normal_quarter _ _,m,one_pow,mul_one,
    ← Rows.patch_full] at k
  exact (p M m (zeros H h)).trans_eq k

lemma endpoint {n : ℕ} (l : 1 ≤ n) (o : (n:ℝ)*s = 1/2)
    (p : Scale n Λ.card x)
    (r : ∀ M : Op (Bits Λ), Progress (H.pair H) s (M ⊗ₖ psi H) (sw Λ Λ)
        n Λ.card x v (Rows.patch H Λ M)) :
    GapAt (generator H (onsite Λ)) H.gibbs (exp (-2*exponent n v*x)) := by
  apply gap_test
  intro M m z
  exact (r M).end_bound p l o (sw_fixed H) (by rw [hs_tensor,m,psi_unit,mul_one])
    (sw_signal H m z) (Rows.patch_nonneg _ _ _)
end Magnets.Twin
