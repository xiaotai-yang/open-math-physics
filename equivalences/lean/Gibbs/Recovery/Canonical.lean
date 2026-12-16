import Gibbs.Recovery.Subsystem

/-!
# The window in trace norm

For an inclusion j of the observed subsystem, the copy has matrix
coefficients sqrt(ρ) j(Eᵢⱼ) sqrt(ρ). The result compares keeping the
window before and after forming this canonical extension.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace State

lemma sqrt_hermitian (ρ : State μ) : (ρ.eval Real.sqrt).IsHermitian := by
  simp only [eval,Matrix.IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

lemma sqrt_square (ρ : State μ) : ρ.eval Real.sqrt * ρ.eval Real.sqrt = ρ.mat := by
  rw [eval,mat,eval]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ρ.Uᴴ ρ.U,star_mul_U,one_mul,← Matrix.mul_assoc (diagonal _) (diagonal _),
    diagonal_mul_diagonal]
  congr 3
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.pos _)]
  rfl

end State
namespace Recovery
variable [Nonempty ι]

def initial (e : Op ι →⋆ₐ[ℂ] Op μ) : Col μ ι :=
  fun i => e (startCol (Classical.arbitrary ι) i)

lemma initial_iso (e : Op ι →⋆ₐ[ℂ] Op μ) : IsometryCol (initial e) :=
  (start_law _).embedded e

lemma initial_mem (e : Op ι →⋆ₐ[ℂ] Op μ) : initial e ∈ Inside ι e :=
  ⟨_,(start_law _).small,fun _ => rfl⟩

def canonical (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) : State (μ × ι) :=
  State.ofMatrix (reduced (ρ.eval Real.sqrt) (initial e)) (reduced_pos _ _)
    (by rw [reduced_trace ρ.sqrt_hermitian (initial_iso _),ρ.sqrt_square,ρ.trace_mat])

lemma canonical_matrix (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) :
    (canonical ρ e).mat = reduced (ρ.eval Real.sqrt) (initial e) :=
  State.ofMatrix_mat _ _ _

lemma canonical_block (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (i j : ι) :
    blockMap i j (canonical ρ e).mat =
      ρ.eval Real.sqrt * e (Matrix.single i j 1) * ρ.eval Real.sqrt := by
  rw [canonical_matrix,reduced_block ρ.sqrt_hermitian]
  simp only [initial,startCol,← embed_star,← map_mul,conjTranspose_single,star_one,
    single_mul_single_same,one_mul]

def windowGap (ρ : State μ) (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ) :=
  CkgGap.trNorm (((canonical ρ (f.comp j)).onAlgebra (levels ι f)).mat -
    (canonical (ρ.onAlgebra f) j).mat)

namespace Spin
variable {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty μ] [Nonempty κ]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {n : Spin τ j f}
  {D : Energy μ} {w : τ → ℝ} {v s : ℝ}

theorem Represents.window_gap (r : n.Represents D.mat)
    (q : (n.net ι).SpeedAt w v)
    (hs : 1 ≤ s) (small : 8*(n.net ι).endCost w * Real.exp (v*s)*s ≤ 1) :
    windowGap D.gibbs j f ≤ windowError ι n w v s := by
  have p := reduction_log D.faithful (fun A => (D.gibbs.onAlgebra_mean f A).symm)
  apply distance_tests
  intro V h k
  have a := r.window p (initial_mem (f.comp j)) (initial_iso j) (fun _ => rfl)
    q hs small h k
  rw [State.log_half (State.onAlgebra_faithful D.faithful f)] at a
  rw [State.onAlgebra_mean,State.mean, State.mean,canonical_matrix,canonical_matrix]
  exact a

end Spin
end Recovery
end Gibbs
