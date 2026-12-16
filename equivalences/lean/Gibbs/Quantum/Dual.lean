import Gibbs.Quantum.Positive

/-!
# Physical states from positive functionals

This proves existence and matrix uniqueness of a Schrödinger output from a
positive unital observable map. The same construction supplies marginals.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma State.mean_nonneg (ρ : State ι) {A : Op ι} (hA : A.PosSemidef) : 0 ≤ ρ.mean A := by
  rw [State.mean_diag]
  refine sum_nonneg fun i _ => mul_nonneg (Complex.nonneg_iff.mpr ⟨ρ.pos i, rfl⟩) ?_
  rw [← Matrix.mul_assoc]
  exact (hA.conjTranspose_mul_mul_same _).diag_nonneg

lemma State.mean_star (ρ : State ι) (A : Op ι) : ρ.mean Aᴴ = star (ρ.mean A) := by
  rw [State.mean, State.mean, ← trace_conjTranspose, conjTranspose_mul, ρ.psd.isHermitian.eq,
    trace_mul_comm]

lemma psd_of_pairings {B : Op ι} (h : ∀ A : Op ι, A.PosSemidef → 0 ≤ (B*A).trace) :
    B.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply State.separates
    intro ρ
    rw [ρ.mean_star, State.mean, trace_mul_comm, Complex.star_def]
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (h _ ρ.psd)).2.symm
  intro x
  have k := h _ (posSemidef_vecMulVec_self_star x)
  rwa [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at k

def represent (f : Op ι →L[ℂ] ℂ) : Op ι :=
  Matrix.of fun i j => f (Matrix.single j i 1)

lemma trace_represent (f : Op ι →L[ℂ] ℂ) (A : Op ι) : trace (represent f * A) = f A := by
  rw [trace_mul_comm, matrix_eq_sum_single A]
  simp only [Matrix.sum_mul, trace_sum, map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [trace_single_mul]
  change A i j • f (Matrix.single i j 1) = _
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

theorem state_of_positive (f : Op ι →L[ℂ] ℂ) (hu : f 1 = 1)
    (hp : ∀ A, A.PosSemidef → 0 ≤ f A) : ∃ ρ : State ι, ∀ A, ρ.mean A = f A := by
  have h : (represent f).PosSemidef :=
    psd_of_pairings fun A hA => by rw [trace_represent]; exact hp A hA
  have t : (represent f).trace = 1 := by
    simpa using (trace_represent f 1).trans hu
  exact ⟨State.ofMatrix _ h t, fun A => by
    rw [State.mean, State.ofMatrix_mat, trace_represent]⟩

lemma State.mat_ext {ρ σ : State ι} (h : ∀ A, ρ.mean A = σ.mean A) : ρ.mat = σ.mat := by
  ext i j : 1
  have k := h (Matrix.single j i 1)
  simpa only [State.mean, trace_mul_comm _ (Matrix.single _ _ _), trace_single_mul, one_smul]
    using k

lemma State.entropy_congr {ρ σ τ υ : State ι} (h : ρ.mat = σ.mat) (k : τ.mat = υ.mat) :
    ρ.entropy τ = σ.entropy υ := by
  rw [State.entropy, State.entropy, ρ.eval_congr σ h, τ.eval_congr υ k, State.mean,
    State.mean, h]

theorem positive_unital_output {T : Generator ι} (h : Positive T) (hu : T 1 = 1)
    (ρ : State ι) : ∃ σ : State ι, ∀ A, σ.mean A = ρ.mean (T A) := by
  apply state_of_positive (ρ.meanMap.comp T)
  · simp [hu]
  · exact fun A hA => ρ.mean_nonneg (h A hA)

theorem Evolves.unique {L : Generator ι} {t : ℝ} {ρ σ η : State ι}
    (h : Evolves L t ρ σ) (k : Evolves L t ρ η) : σ.mat = η.mat :=
  State.mat_ext fun A => (h A).trans (k A).symm

end Gibbs
