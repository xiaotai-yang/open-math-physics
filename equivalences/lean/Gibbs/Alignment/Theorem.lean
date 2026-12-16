import Gibbs.Alignment.Match
import Gibbs.Entropy.Unitary

/-! # A local unitary aligns pure vectors with close marginals -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {x y : Ket μ} {ρ σ : State μ} {δ : ℝ}

lemma Renders.rotate (p : Renders x ρ) {U : Op μ} (h : U ∈ unitary (Op μ)) :
    Renders (U*x) (ρ.conjBy h) := by
  rw [Renders,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U x xᴴ,
    show x*xᴴ = ρ.mat from p,State.mat,State.mat,State.eval_conjBy]

lemma Renders.distance (p : Renders x ρ) (q : Renders y σ)
    (a : 2 - 2*(trace (yᴴ * x)).re ≤ δ) :
    Within ρ σ (2*Real.sqrt δ) := by
  letI := ρ.has_index
  have z (w : Ket μ) (η : State μ) (k : Renders w η) : wᴴᴴ * wᴴ = η.mat := by
    rw [conjTranspose_conjTranspose]
    exact k
  have k := amplitude_distance ((congrArg trace (z x ρ p)).trans ρ.trace_mat)
    ((congrArg trace (z y σ q)).trans σ.trace_mat)
  rw [z x ρ p,z y σ q,conjTranspose_conjTranspose,trace_mul_comm x] at k
  exact k.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a) zero_le_two)

lemma Renders.close (p : Renders x ρ) (q : Renders y σ)
    (a : 2 - 2*(trace (yᴴ * x)).re ≤ δ) : matHsNorm (x-y) ≤ Real.sqrt δ := by
  rw [hs_distance p.unit q.unit]
  have t : trace (xᴴ * y) = star (trace (yᴴ * x)) := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [t,Complex.star_def,Complex.conj_re]
  exact Real.sqrt_le_sqrt a

/-- Uhlmann alignment in the commutant of any full matrix subalgebra.
The quadratic loss is at most the unhalved trace distance. -/
theorem local_unitary (f : Op ι →⋆ₐ[ℂ] Op μ) (p : Pure ρ) (q : Pure σ)
    (h : Within (ρ.onAlgebra f) (σ.onAlgebra f) δ) :
    ∃ (U : Op μ) (u : U ∈ unitary (Op μ)), Fixed f U ∧
      Within (ρ.conjBy u) σ (2*Real.sqrt δ) := by
  obtain ⟨x,p⟩ := p
  obtain ⟨y,q⟩ := q
  obtain ⟨U,u,a,k⟩ := match_unitary f p q h
  exact ⟨U,u,a,(p.rotate u).distance q k⟩

end Alignment
end Gibbs
