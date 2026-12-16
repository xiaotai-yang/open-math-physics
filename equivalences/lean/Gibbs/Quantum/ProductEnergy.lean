import Gibbs.Quantum.Tensor
import Gibbs.Quantum.Dual

/-!
# Cutting all interactions across a partition gives an exact product state
Two unrelated finite Hamiltonians can each be fully noncommuting internally.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Energy

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Nonempty ι] [Nonempty κ] (D : Energy ι) (K : Energy κ)

omit [Nonempty κ] in
lemma gibbs_congr {D H : Energy ι} (e : D.mat = H.mat) : D.gibbs.mat = H.gibbs.mat := by
  have hz : (D.Z : ℂ) = H.Z := by rw [← partition_mat, ← partition_mat, e]
  have h := D.boltzmann
  rw [e, ← H.boltzmann, ← hz] at h
  have u := congrArg (fun A : Op ι => (D.Z : ℂ)⁻¹ • A) h
  simpa only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne'), one_smul] using u

def relabel (e : κ ≃ ι) : Energy κ where
  U := D.U.submatrix e e
  unit := (D.gibbs.relabel e).unit
  E x := D.E (e x)

omit [Nonempty κ] in
lemma relabel_mat (e : κ ≃ ι) : (D.relabel e).mat = D.mat.submatrix e e := by
  rw [mat, mat, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e,
    submatrix_diagonal_equiv, ← conjTranspose_submatrix]
  rfl

omit [Nonempty κ] in
lemma relabel_Z (e : κ ≃ ι) : (D.relabel e).Z = D.Z :=
  e.sum_comp (fun i => exp (-D.E i))

lemma relabel_gibbs (e : κ ≃ ι) : (D.relabel e).gibbs = D.gibbs.relabel e := by
  unfold gibbs State.relabel
  congr 1
  funext i
  rw [relabel_Z]
  rfl

def pair : Energy (ι × κ) where
  U := D.U ⊗ₖ K.U
  unit := (D.gibbs.prod K.gibbs).unit
  E x := D.E x.1 + K.E x.2

omit [Nonempty ι] [Nonempty κ] in
lemma diag_pair :
    (diagonal (fun x : ι × κ => ((D.E x.1 + K.E x.2 : ℝ) : ℂ))) =
      (diagonal (fun i => (D.E i : ℂ)) ⊗ₖ (1 : Op κ)) +
      ((1 : Op ι) ⊗ₖ diagonal (fun j => (K.E j : ℂ))) := by
  rw [← diagonal_one (n := ι), ← diagonal_one (n := κ),
    diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
  simp

lemma pair_mat :
    (D.pair K).mat = (D.mat ⊗ₖ (1 : Op κ)) + ((1 : Op ι) ⊗ₖ K.mat) := by
  simp only [pair, mat, diag_pair, Matrix.mul_add, Matrix.add_mul, conjTranspose_kronecker,
    ← mul_kronecker_mul, mul_one, U_mul_star]

lemma pair_Z : (D.pair K).Z = D.Z * K.Z := by
  simp only [pair, Z, Fintype.sum_prod_type, Finset.sum_mul_sum, neg_add, exp_add]

lemma pair_gibbs : (D.pair K).gibbs = D.gibbs.prod K.gibbs := by
  unfold gibbs State.prod
  congr 1
  funext x
  rw [pair_Z]
  simp only [pair, neg_add, exp_add, div_mul_div_comm]

omit [Nonempty κ] in
/-- Equality of all expectations is insensitive to the spectral frame chosen. -/
lemma mean_eq_of_mat_eq {H : Energy ι} (e : H.mat = D.mat) (A : Op ι) :
    H.gibbs.mean A = D.gibbs.mean A := by
  rw [State.mean, State.mean, gibbs_congr e]

lemma product_test {H : Energy (ι × κ)}
    (e : H.mat = (D.mat ⊗ₖ (1 : Op κ)) + ((1 : Op ι) ⊗ₖ K.mat))
    (A : Op ι) (B : Op κ) :
    H.gibbs.mean (A ⊗ₖ B) = D.gibbs.mean A * K.gibbs.mean B := by
  rw [← D.pair_mat K] at e
  rw [mean_eq_of_mat_eq _ e, pair_gibbs, State.prod_mean]

/-- Adjoining a finite, decoupled bath leaves every system test unchanged. -/
lemma bath_test {H : Energy (ι × κ)} (e : H.mat = D.mat ⊗ₖ (1 : Op κ)) (A : Op ι) :
    H.gibbs.mean (A ⊗ₖ (1 : Op κ)) = D.gibbs.mean A := by
  let Z₀ := Energy.ofHermitian (0 : Op κ) isHermitian_zero
  have u : H.mat = (D.mat ⊗ₖ (1 : Op κ)) + ((1 : Op ι) ⊗ₖ Z₀.mat) := by
    simp [Z₀,e]
  rw [product_test D Z₀ u, State.mean_one, mul_one]

end Gibbs.Energy
