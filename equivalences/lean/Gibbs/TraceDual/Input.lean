import Gibbs.TraceDual.Evolution

/-! # A rectangular input represented by a linear map on the joint state -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.TraceDual
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
variable {L : Op κ →L[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}

def input (f : Op κ →⋆ₐ[ℂ] Op μ) (B C : Op μ) :=
  dual ((both Cᴴ B).comp (embedding f))

lemma input_read (f : Op κ →⋆ₐ[ℂ] Op μ) (B C S : Op μ) (T : Op κ) :
    trace (input f B C S * T) = trace (S * (Cᴴ * f T * B)) := read _ _ _

lemma input_eq (f : Op κ →⋆ₐ[ℂ] Op μ) (B C S : Op μ) :
    input f B C S = dual (embedding f) (B*S*Cᴴ) := by
  rw [input,respect,dual_both]

lemma input_pos (f : Op κ →⋆ₐ[ℂ] Op μ) (B : Op μ) (p : S.PosSemidef) :
    0 ≤ input f B B S := by
  rw [input_eq]
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply psd_of_pairings
  intro T q
  rw [read,embedding_apply]
  have u := (p.mul_mul_conjTranspose_same B)
  obtain ⟨Z,rfl⟩ := CKG.psd_factor q
  rw [map_mul,embed_star,←Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc]
  exact (u.mul_mul_conjTranspose_same _).trace_nonneg

lemma input_one (f : Op κ →⋆ₐ[ℂ] Op μ) (S : Op μ) :
    input f 1 1 S = dual (embedding f) S := by
  rw [input_eq,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]

lemma input_mass (f : Op κ →⋆ₐ[ℂ] Op μ) (B C S : Op μ) :
    Envelope.mass (input f B C S) = Envelope.mass (B*S*Cᴴ) := by rw [input_eq,mass]

end Gibbs.TraceDual
