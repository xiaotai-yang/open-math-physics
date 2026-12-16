import Gibbs.Reference.Schatten
import Gibbs.Propagation.Input
import Gibbs.Tables.Spatial

/-!
# The exact trace norm in the family hypotheses

Our locality proofs estimate every test operator. Here we identify the norm
defined by those tests with the sum of singular values, with no dimension
factor and no loss of a factor two. All identities hold for singular inputs.
-/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace State
variable (ρ σ : State ι)

include ρ in
lemma has_index : Nonempty ι := by
  by_contra! h
  simpa using ρ.sum

theorem eval_eq (f : ℝ → ℝ) : ρ.eval f = hermFn ρ.psd.1 f :=
  ρ.eval_congr (ofMatrix _ ρ.psd ρ.trace_mat) (by simp) f

lemma mean_sub_eq (A : Op ι) :
    ρ.mean A - σ.mean A = (A * (ρ.mat - σ.mat)).trace := by
  rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub]
  rfl

/-- Operational characterization of the full, unhalved trace distance. -/
theorem tests_iff {δ : ℝ} :
    (∀ A, ‖ρ.mean A - σ.mean A‖ ≤ δ * ‖A‖) ↔ trNorm (ρ.mat - σ.mat) ≤ δ := by
  letI : Nonempty ι := ρ.has_index
  constructor
  · intro h
    apply trNorm_le_of_forall_unitary
    intro U hu
    have normU : ‖U‖ = 1 := opNorm_unitary hu
    rw [← mean_sub_eq]
    exact (h U).trans (by rw [normU,mul_one])
  · intro h A
    rw [mean_sub_eq, mul_comm δ]
    exact (norm_trace_mul_le_opNorm_mul_trNorm A _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem sqrt_distance {δ : ℝ} (h : ∀ A, ‖ρ.mean A - σ.mean A‖ ≤ δ * ‖A‖) :
    matHsNormSq (ρ.eval Real.sqrt - σ.eval Real.sqrt) ≤ δ := by
  rw [eval_eq, eval_eq]
  exact (powers_stormer ρ.psd σ.psd).trans ((ρ.tests_iff σ).mp h)

end State

variable {d : ℕ} {Λ I : Region d}

def reduce (h : I ⊆ Λ) (ρ : State (Bits Λ)) : State (Bits I) :=
  (ρ.factor (split h)).choose

@[simp] theorem reduce_mean (h : I ⊆ Λ) (ρ : State (Bits Λ)) (A : Op (Bits I)) :
    (reduce h ρ).mean A = ρ.mean (localOp h A) := (ρ.factor (split h)).choose_spec A

def Exterior.reduced {X : Region d} (E : Exterior Λ X) (D : Energy (Bits Λ))
    (h : I ⊆ Λ) : State (Bits I) := reduce h (E.physical D).choose

@[simp] lemma Exterior.reduced_mean {X : Region d} (E : Exterior Λ X)
    (D : Energy (Bits Λ)) (h : I ⊆ Λ) (A : Op (Bits I)) :
    (E.reduced D h).mean A = E.value D (localOp h A) := by
  rw [reduced, reduce_mean, (E.physical D).choose_spec]

theorem insensitive_iff_trace (S : Sample d) (h : I ⊆ S.sites) (r : ℕ) (δ : ℝ) :
    InsensitiveAt S I h r δ ↔
    ∀ E : Exterior S.sites (hood S.sites I r),
      trNorm ((E.reduced S.energy h).mat - (reduce h S.target).mat) ≤ δ := by
  unfold InsensitiveAt
  simp only [← State.tests_iff, Exterior.reduced_mean, reduce_mean]

/-- Mixing at the same error and time, stated with the physical output. -/
theorem rapid_iff_trace (S : Sample d) (A B : ℝ) (ha : 0 < A) (hb : 0 < B) :
    RapidAt S.sampler S.target S.size A B ↔
    ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ t : ℝ, mixTime A B S.size ε ≤ t →
      ∀ ρ : State S.Space, ∃ σ, Evolves S.sampler t ρ σ ∧
        trNorm (σ.mat - S.target.mat) ≤ ε := by
  constructor
  · intro k ε ep el t ht ρ
    obtain ⟨σ,u⟩ := S.exists_output ρ
      ((mixTime_nonneg S.size ha.le hb.le ep (by linarith)).trans ht)
    exact ⟨σ,u,(σ.tests_iff _).mp fun O => by rw [u O]; exact k ε ep el t ht ρ O⟩
  · intro k ε ep el t ht ρ O
    obtain ⟨σ,u,v⟩ := k ε ep el t ht ρ
    rw [← u O]
    exact (σ.tests_iff _).mpr v O

end Gibbs
