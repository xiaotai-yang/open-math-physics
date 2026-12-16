import Gibbs.Interfaces.Trace
import Gibbs.Reference.Entropy

/-!
# Von Neumann entropy, partial traces and conditioning

This file connects the spectral frames used throughout the sampler proof to
the adapted matrix results in CkgGap. The system dimension alone appears
in the continuity bound, even when the memory changes.
-/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace Gibbs.State
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

def vonNeumann (ρ : State ι) := -ρ.negEntropy

lemma vonNeumann_eq (ρ : State ι) : ρ.vonNeumann = vnEntropy ρ.psd := by
  rw [vnEntropy_eq_of_unitary_diag ρ.psd ρ.unit ρ.p rfl, vonNeumann, negEntropy]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases (ρ.pos i).eq_or_lt with e|e
  · simp [xlogx,← e]
  · rw [xlogx,if_neg (not_le.mpr e)]

lemma vonNeumann_congr {ρ σ : State ι} (h : ρ.mat = σ.mat) :
    ρ.vonNeumann = σ.vonNeumann := by
  rw [vonNeumann_eq,vonNeumann_eq]
  exact vnEntropy_congr _ _ h

variable (ρ σ : State (ι × κ))

def first : State ι := ofMatrix (matPtrace2 ρ.mat) (posSemidef_matPtrace2 ρ.psd)
  ((trace_matPtrace2 _).trans ρ.trace_mat)

def second : State κ := ofMatrix (matPtrace1 ρ.mat) (posSemidef_matPtrace1 ρ.psd)
  ((trace_matPtrace1 _).trans ρ.trace_mat)

@[simp] lemma first_mat : ρ.first.mat = matPtrace2 ρ.mat := ofMatrix_mat _ _ _
@[simp] lemma second_mat : ρ.second.mat = matPtrace1 ρ.mat := ofMatrix_mat _ _ _

@[simp] lemma first_mean (A : Op ι) :
    ρ.first.mean A = ρ.mean (A ⊗ₖ (1:Op κ)) := by
  rw [mean, first_mat, mean, ← trace_mul_matKron_left]
  rfl

@[simp] lemma second_mean (A : Op κ) :
    ρ.second.mean A = ρ.mean ((1:Op ι) ⊗ₖ A) := by
  rw [mean, second_mat, mean, ← trace_mul_matKron_right]
  rfl

lemma marginal_second : ρ.Marginal ρ.second := fun _ => (second_mean _ _).symm

lemma Marginal.unique {ρ : State (ι × κ)} {η : State κ} (h : ρ.Marginal η) :
    ρ.second.mat = η.mat := mat_ext fun A => (ρ.second_mean A).trans (h A)

def conditional := ρ.vonNeumann - ρ.second.vonNeumann

lemma conditional_eq : ρ.conditional = condEntropy ρ.psd := by
  rw [conditional,condEntropy,vonNeumann_eq,vonNeumann_eq,
    vnEntropy_congr _ (posSemidef_matPtrace1 ρ.psd) ρ.second_mat]

theorem winter {ε : ℝ} (h : ∀ A, ‖ρ.mean A - σ.mean A‖ ≤ 2 * ε * ‖A‖) :
    |ρ.conditional - σ.conditional| ≤
      2 * ε * log (Fintype.card ι) + (1 + ε) * binEntropy (ε / (1 + ε)) := by
  letI : Nonempty ι := ρ.first.has_index
  letI : Nonempty κ := ρ.second.has_index
  rw [conditional_eq,conditional_eq]
  exact winter_condEntropy_continuity ρ.psd σ.psd ρ.trace_mat σ.trace_mat
    (by linarith [(ρ.tests_iff σ).mp h])

theorem conditional_bound : |ρ.conditional| ≤ log (Fintype.card ι) := by
  letI : Nonempty ι := ρ.first.has_index
  letI : Nonempty κ := ρ.second.has_index
  rw [conditional_eq]
  exact abs_condEntropy_le_log_card ρ.psd ρ.trace_mat

def cmi (ω : State ((ι × κ) × μ)) :=
  ω.first.conditional - (ω.relabel (Equiv.prodAssoc ι κ μ).symm).conditional

theorem cmi_nonneg (ω : State ((ι × κ) × μ)) : 0 ≤ ω.cmi := by
  letI : Nonempty ι := ω.first.first.has_index
  letI : Nonempty κ := ω.first.second.has_index
  letI : Nonempty μ := ω.second.has_index
  let e := (Equiv.prodAssoc ι κ μ).symm
  have k : (ω.relabel e).vonNeumann = ω.vonNeumann := by
    rw [vonNeumann,vonNeumann,negEntropy,negEntropy]
    exact congrArg Neg.neg (Equiv.sum_comp e (fun x => ω.p x * log (ω.p x)))
  have b := strong_subadditivity ω.psd
  have firstE : ω.first.vonNeumann = vnEntropy (posSemidef_matPtrace2 ω.psd) :=
    (vonNeumann_eq _).trans (vnEntropy_congr _ _ ω.first_mat)
  have secondE : ω.first.second.vonNeumann =
      vnEntropy (posSemidef_matPtrace1 (posSemidef_matPtrace2 ω.psd)) := by
    rw [vonNeumann_eq]
    exact vnEntropy_congr _ _ (by rw [second_mat,first_mat])
  have lastE : (ω.relabel e).second.vonNeumann =
      vnEntropy (posSemidef_matPtrace1 (matReindex_posSemidef e ω.psd)) := by
    rw [vonNeumann_eq]
    exact vnEntropy_congr _ _ (by rw [second_mat,relabel_mat]; rfl)
  change 0 ≤ ω.first.conditional - (ω.relabel e).conditional
  rw [conditional,conditional,k,firstE,secondE,lastE,vonNeumann_eq]
  dsimp only at b
  dsimp only [e]
  linarith only [b]

end Gibbs.State
