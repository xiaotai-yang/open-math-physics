import Gibbs.Copy.Blocks

/-! # The physical system with a copied patch, for any normalized amplitude -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
open Double Recovery Regularization
namespace Copy

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {β : ℝ}

variable [Nonempty ι]

lemma reduced_at (Y : Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (i j : ι) :
    blockMap i j (reduced Y (initial e)) =
      Y * e (Matrix.single i j 1) * Yᴴ := by
  rw [show blockMap i j (reduced Y (initial e)) =
    Y * (initial e i)ᴴ * (Y * (initial e j)ᴴ)ᴴ from rfl,conjTranspose_mul,
    conjTranspose_conjTranspose,←Matrix.mul_assoc,Matrix.mul_assoc Y (initial e i)ᴴ]
  simp only [initial,startCol,←embed_star,←map_mul,conjTranspose_single,star_one,
    single_mul_single_same,one_mul]

omit [Nonempty ι] in
lemma act_sum (Y : Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (L : Op (μ × ι)) :
    trace (Yᴴ * act (StarAlgHom.id ℂ (Op μ)) e L Y) =
      ∑ i, ∑ j, probe Y (blockMap i j L) (e (Matrix.single j i 1)) := by
  simp only [act,Matrix.mul_sum,trace_sum,probe_eq]
  rfl

lemma reduced_act (Y : Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (L : Op (μ × ι)) :
    trace (Yᴴ * act (StarAlgHom.id ℂ (Op μ)) e L Y) = trace (reduced Y (initial e)*L) := by
  rw [trace_blocks,act_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [reduced_at,trace_mul_comm]
  rfl

def part (Y : Op μ) (h : trace (Yᴴ * Y) = 1) (e : Op ι →⋆ₐ[ℂ] Op μ) : State (μ × ι) :=
  State.ofMatrix (reduced Y (initial e)) (reduced_pos _ _) (by
    have b := reduced_act Y e 1
    rwa [act_one,mul_one,eq_comm,h] at b)

lemma part_vector (h : trace (Yᴴ * Y) = 1) (e : Op ι →⋆ₐ[ℂ] Op μ) :
    VectorState (StarAlgHom.id ℂ (Op μ)) e Y (part Y h e) := by
  intro L
  rw [reduced_act, State.mean,part,State.ofMatrix_mat]

lemma part_canonical (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ)
    (h : trace ((ρ.eval sqrt)ᴴ*ρ.eval sqrt) = 1) :
    part (ρ.eval sqrt) h e = canonical ρ e := rfl

end Copy
end Gibbs
