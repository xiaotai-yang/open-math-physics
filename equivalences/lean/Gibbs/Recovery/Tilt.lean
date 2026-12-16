import Gibbs.Recovery.Orbit
import Gibbs.Recovery.Support

/-!
# Alignment by a contraction

Acting on one vector by sqrt(η) sqrt(δ)⁺ makes the new reduced
density bounded by η. Its overlap equals the affinity of δ and η.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

lemma overlap_distance (δ η : State μ) :
    2 - 2 * (trace (η.eval Real.sqrt * δ.eval Real.sqrt)).re ≤
      CkgGap.trNorm (δ.mat - η.mat) := by
  apply le_trans _ (δ.sqrt_distance η ((δ.tests_iff η).mpr le_rfl))
  rw [CkgGap.matHsNormSq,CkgGap.matInner,conjTranspose_sub,δ.sqrt_hermitian.eq,
    η.sqrt_hermitian.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,δ.sqrt_square,
    η.sqrt_square,trace_sub,trace_sub,trace_sub,δ.trace_mat,η.trace_mat,
    trace_mul_comm (δ.eval Real.sqrt)]
  simp only [Complex.sub_re,Complex.one_re]
  linarith

variable {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op ι →⋆ₐ[ℂ] Op μ}
  {X : Op μ} {δ η : State (κ × ι)}

lemma VectorState.gain (p : VectorState f e X δ) (η : State (κ × ι)) :
    2 - 2 * (trace (Xᴴ * act f e (transferRoot δ η) X)).re ≤
      CkgGap.trNorm (δ.mat-η.mat) := by
  rw [p,State.mean,trace_mul_comm,transfer_mat]
  exact overlap_distance _ _

lemma VectorState.reweighted (p : VectorState f e X δ) (η : State (κ × ι))
    (L : Op (κ × ι)) :
    let Y := act f e (transferRoot δ η) X
    trace ((act f e L Y)ᴴ * act f e L Y) ≤ η.mean (Lᴴ*L) := by
  dsimp only
  let V := transferRoot δ η
  have k := ((transfer_bound δ η).mul_mul_conjTranspose_same L).trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub] at k
  have a := sub_nonneg.mp k
  rw [← act_mul,p.product,State.mean,State.mean,conjTranspose_mul]
  apply le_trans _ (a.trans (le_of_eq _))
  · apply le_of_eq
    change trace (δ.mat * (Vᴴ * Lᴴ * (L * V))) = trace (L * (V * δ.mat * Vᴴ) * Lᴴ)
    rw [← Matrix.mul_assoc δ.mat,trace_mul_comm _ (L * V)]
    simp only [Matrix.mul_assoc]
  · rw [trace_mul_cycle,trace_mul_comm η.mat]

end Gibbs.Recovery
