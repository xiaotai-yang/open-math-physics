import Gibbs.Entropy.Convexity
import Gibbs.Quantum.Dual
import Gibbs.Quantum.Embedding

/-!
# Data processing for noncommuting states

A Heisenberg map need only preserve adjoints and satisfy the Schwarz
inequality. The output support inclusion is proved along with the bound.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Schwarz (T : Op κ → Op ι) : Prop where
  star : ∀ A, T Aᴴ = (T A)ᴴ
  diff : ∀ A, (T (Aᴴ * A) - (T A)ᴴ * T A).PosSemidef

namespace Schwarz
variable {T : Op κ → Op ι}

omit [DecidableEq ι] [DecidableEq κ] in
lemma rev (s : Schwarz T) (A : Op κ) :
    (T (A * Aᴴ) - T A * (T A)ᴴ).PosSemidef := by
  simpa only [s.star,conjTranspose_conjTranspose] using s.diff Aᴴ

lemma embed (f : Op κ →⋆ₐ[ℂ] Op ι) : Schwarz f := by
  refine ⟨embed_star f, fun X => ?_⟩
  rw [map_mul,embed_star,sub_self]
  exact PosSemidef.zero

lemma re_le {A B : Op ι} (h : (A-B).PosSemidef) (ρ : State ι) :
    (ρ.mean B).re ≤ (ρ.mean A).re := by
  have k := (Complex.nonneg_iff.mp (ρ.mean_nonneg h)).1
  rwa [State.mean_diff, Complex.sub_re, sub_nonneg] at k

theorem data_processing (s : Schwarz T) {ρ σ : State ι} {τ υ : State κ}
    (h : ρ.Covered σ) (f : ∀ X, τ.mean X = ρ.mean (T X))
    (g : ∀ X, υ.mean X = σ.mean (T X)) :
    τ.Covered υ ∧ τ.entropy υ ≤ ρ.entropy σ := by
  apply State.compare_trials h
  intro t ht X
  refine ⟨T X,?_⟩
  simp only [State.trial,f,g]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (re_le (s.diff X) ρ) ht.1))
    (mul_le_mul_of_nonneg_left (re_le (s.rev X) σ) (sub_nonneg.mpr ht.2.le))

end Schwarz

theorem restrict_entropy (f : Op κ →⋆ₐ[ℂ] Op ι) {ρ σ : State ι} {τ υ : State κ}
    (h : ρ.Covered σ) (a : ∀ X, τ.mean X = ρ.mean (f X))
    (b : ∀ X, υ.mean X = σ.mean (f X)) :
    τ.Covered υ ∧ τ.entropy υ ≤ ρ.entropy σ :=
  (Schwarz.embed f).data_processing h a b

end Gibbs
