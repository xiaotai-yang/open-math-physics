import Gibbs.Double.Amplitude
import Gibbs.Entropy.AmplifiedReset
import Gibbs.Double.Distance

/-!
# Restrict a canonical vector to both copies of a subsystem

The estimate pays for a single window, and for one square-root
continuity step when two physical windows are compared.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] {δ ε : ℝ}

def doubled (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) : State (ι × ι) :=
  (canonical ρ e).onAlgebra (levels ι e)

lemma vector_doubled (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) :
    VectorState e e (ρ.eval Real.sqrt) (doubled ρ e) := window_vector ρ e e

lemma doubled_test (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (X Y : Op ι) :
    (doubled ρ e).mean (X ⊗ₖ Y) =
      trace (ρ.eval Real.sqrt * (e X * ρ.eval Real.sqrt * e Yᵀ)) := by
  rw [← vector_doubled ρ e _,act_tensor,ρ.sqrt_hermitian.eq]

lemma Within.doubled {ρ σ : State μ} (h : Within ρ σ δ) (e : Op ι →⋆ₐ[ℂ] Op μ) :
    Within (Double.doubled ρ e) (Double.doubled σ e) (2 * Real.sqrt δ) :=
  (vector_distance (vector_doubled ρ e) (vector_doubled σ e)).trans
    (mul_le_mul_of_nonneg_left h.root zero_le_two)

omit [Nonempty ι] in
lemma levels_comp (f : Op κ →⋆ₐ[ℂ] Op μ) (j : Op ι →⋆ₐ[ℂ] Op κ)
    (A : Op (ι × ι)) :
    levels ι f (levels ι j A) = levels ι (f.comp j) A := by
  apply block_ext
  intro i k
  rw [block_levels,block_levels,block_levels]
  rfl

lemma window {ρ : State μ} {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
    (h : windowGap ρ j f ≤ δ) :
    Within (doubled ρ (f.comp j)) (doubled (ρ.onAlgebra f) j) δ := by
  have z : Within ((canonical ρ (f.comp j)).onAlgebra (levels ι f))
      (canonical (ρ.onAlgebra f) j) δ := h
  have k := z.restrict (levels ι j)
  rw [Within,← State.tests_iff] at k ⊢
  simp only [doubled,State.onAlgebra_mean,levels_comp] at k ⊢
  exact k

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

lemma compare {ρ : State μ} {σ : State ν} {j : Op ι →⋆ₐ[ℂ] Op κ}
    {f : Op κ →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op ν} {t : ℝ}
    (h : windowGap ρ j f ≤ δ) (p : windowGap σ j g ≤ ε)
    (k : Within (ρ.onAlgebra f) (σ.onAlgebra g) t) :
    Within (doubled ρ (f.comp j)) (doubled σ (g.comp j))
      (δ + 2*Real.sqrt t + ε) :=
  ((window h).trans (k.doubled j)).trans (window p).symm

end Double
end Gibbs
