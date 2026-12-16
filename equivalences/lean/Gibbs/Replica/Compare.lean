import Gibbs.Replica.Readout

/-! # One channel gives a comparison for both choices of the Hamiltonian -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op α →⋆ₐ[ℂ] Op μ}
  {D E : Energy μ} {X Y : Op μ} {δ ε : ℝ}

open Contraction Double
variable [Nonempty μ]

theorem compare (P : Channel (levels Bool j) (levels Bool f)) (h : Layer j f e)
    (a : Within (joint D E).gibbs
      (P.send ((joint D E).gibbs.onAlgebra (levels Bool f))) ε)
    (k : Within (D.gibbs.onAlgebra e) (E.gibbs.onAlgebra e) δ)
    (b : Contraction.Remote j f X) (x : X.IsHermitian) (n : ‖X‖ ≤ 1) :
    ‖D.gibbs.mean X - E.gibbs.mean X‖ ≤ δ + 2*ε := by
  have m : Contraction.Remote (levels Bool j) (levels Bool f) (leftOp μ Bool X) := by
    intro A
    rw [← StarAlgHom.comp_apply (levels Bool f) (levels Bool j),level_comp]
    exact level_commute (f:=f.comp j) (X:=X) (fun Z => b Z) A
  obtain ⟨Y,_,v,l⟩ := readout P (flagged_layer h) _ a m
    (embed_hermitian _ x) ((embed_norm _ _).trans n) sign_bound
    ⟨sign ι,by rw [sign_map,sign_map]⟩
  rw [StarAlgHom.comp_apply,signed,signed,← sub_div,norm_div,Complex.norm_ofNat,
    div_le_iff₀ zero_lt_two] at l
  have t := (k.tests Y).trans (mul_le_of_le_one_right k.nonneg v)
  rw [State.onAlgebra_mean,State.onAlgebra_mean] at t
  have u := (norm_add_le _ _).trans (add_le_add l t)
  rw [sub_add_cancel] at u
  linarith

end Gibbs.Replica
