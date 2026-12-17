import Magnets.Dress.Result
import Gibbs.Recovery.Channel

/-! # Embedding a small real device in a larger Hilbert space -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma embed_unitary (f : Op μ →⋆ₐ[ℂ] Op κ) (p : A ∈ unitary (Op μ)) :
    f A ∈ unitary (Op κ) := by
  rw [Unitary.mem_iff,←map_star,←map_mul,←map_mul,p.1,p.2,map_one]
  exact ⟨rfl,rfl⟩

lemma embed_ne [Nonempty κ] (f : Op μ →⋆ₐ[ℂ] Op κ) (p : A ≠ 0) : f A ≠ 0 := by
  intro h
  obtain ⟨i,j,l⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! t
    exact p (Matrix.ext t)
  have z (b : μ) : f (Matrix.single b b (1:ℂ)) = 0 := by
    have u := congrArg f (single_mul_mul_single b i j b (A i j)⁻¹ A 1)
    rw [map_mul,map_mul,h,Matrix.mul_zero,Matrix.zero_mul,inv_mul_cancel₀ l,mul_one] at u
    exact u.symm
  have e : f 1 = 0 := by rw [←Matrix.sum_single_one,map_sum];exact sum_eq_zero fun b _ => z b
  rw [map_one] at e
  exact one_ne_zero e

lemma Gap.embed (f : Op μ →⋆ₐ[ℂ] Op κ) (p : Gap H P a) : Gap (f H) (f P) a := by
  refine ⟨Recovery.Channel.embed_positive f p.nn,p.proj.embed f,p.cost,?_⟩
  simpa only [map_sub,map_smul,map_one] using Recovery.Channel.embed_positive f p.bound

lemma ground_from (p : Projection P) (h : P ≠ 0) (n : H*P = 0) :
    ∃ ρ : State μ, avg ρ H = 0 := by
  have z := p.pos.trace_eq_zero_iff.not.mpr h
  have t : 0 ≤ (trace P)⁻¹ := by
    obtain ⟨a,b⟩ := Complex.nonneg_iff.mp p.pos.trace_nonneg
    rw [Complex.nonneg_iff,Complex.inv_re,Complex.inv_im,←b]
    exact ⟨div_nonneg a (Complex.normSq_nonneg _),by simp⟩
  have e : trace ((trace P)⁻¹ • P) = 1 := by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ z]
  refine ⟨State.ofMatrix _ (p.pos.smul t) e,?_⟩
  rw [avg,State.mean,State.ofMatrix_mat,trace_mul_comm,Matrix.mul_smul,n,smul_zero,trace_zero]
  rfl

end Chiral
end Magnets
