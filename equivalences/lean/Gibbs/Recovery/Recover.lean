import Gibbs.Recovery.Amplify

/-! # A channel on the separating layer from the canonical window -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}

def imageVector (P : Channel j f) (σ : State κ) :=
  stack (f (σ.eval Real.sqrt) * P.W) (f (σ.eval Real.sqrt) * P.V)

lemma image_gram (P : Channel j f) (σ : State κ) :
    (imageVector P σ)ᴴ * imageVector P σ = (P.send σ).mat := by
  rw [imageVector,stack_product,P.sent,P.formula]
  have q (Z : Op μ) : (f (σ.eval Real.sqrt) * Z)ᴴ * (f (σ.eval Real.sqrt) * Z) =
      Zᴴ * f σ.mat * Z := by
    rw [conjTranspose_mul,← embed_star,σ.sqrt_hermitian.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc Zᴴ,← map_mul,σ.sqrt_square]
  rw [q,q]

lemma Channel.error [Nonempty μ] (P : Channel j f) (ρ : State μ) (σ : State κ) :
    CkgGap.trNorm (ρ.mat - (P.send σ).mat) ≤
      2 * Real.sqrt (2-2*(trace ((ρ.eval Real.sqrt)ᴴ * (f (σ.eval Real.sqrt) * P.W))).re) := by
  let A := stack (ρ.eval Real.sqrt) 0
  have k : Aᴴ * A = ρ.mat := by
    rw [show A = stack (ρ.eval Real.sqrt) 0 from rfl,stack_product,conjTranspose_zero,mul_zero,add_zero,
      ρ.sqrt_hermitian.eq,ρ.sqrt_square]
  have t := amplitude_distance ((congrArg trace k).trans ρ.trace_mat)
    ((congrArg trace (image_gram P σ)).trans (P.send σ).trace_mat)
  rw [k,image_gram, show A = stack (ρ.eval Real.sqrt) 0 from rfl,imageVector,stack_product,
    conjTranspose_zero,zero_mul,add_zero] at t
  exact t

variable [Nonempty ι] [Nonempty κ] [Nonempty μ]

theorem align_vector (ρ : State μ) (s : σ.Faithful) (j : Op ι →⋆ₐ[ℂ] Op κ)
    (f : Op κ →⋆ₐ[ℂ] Op μ) :
    ∃ P : Channel j f, CkgGap.trNorm (ρ.mat - (P.send σ).mat) ≤
      2 * Real.sqrt (CkgGap.trNorm (((canonical ρ (f.comp j)).onAlgebra (levels ι f)).mat -
        (canonical σ j).mat)) := by
  let δ := (canonical ρ (f.comp j)).onAlgebra (levels ι f)
  let η := canonical σ j
  have p := window_vector ρ (f.comp j) f
  let Y := act f (f.comp j) (transferRoot δ η) (ρ.eval Real.sqrt)
  have h : Dominated f j Y (σ.eval Real.sqrt) := by
    intro L
    dsimp only
    rw [(canonical_vector σ j).product]
    exact p.reweighted η L
  obtain ⟨T,a,b⟩ := inverse_root s
  obtain ⟨t,u,v⟩ := h.normalize a b
  obtain ⟨V,w,x⟩ := completion t (deficit_pos v)
  let P : Channel j f := ⟨_,V,t,w,x⟩
  refine ⟨P,(P.error ρ σ).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))⟩
  rw [show f (σ.eval Real.sqrt) * P.W = Y from u]
  exact p.gain η

theorem recover (ρ : State μ) (h : ρ.Faithful) (j : Op ι →⋆ₐ[ℂ] Op κ)
    (f : Op κ →⋆ₐ[ℂ] Op μ) :
    ∃ P : Channel j f,
      CkgGap.trNorm (ρ.mat - (P.send (ρ.onAlgebra f)).mat) ≤ 2 * Real.sqrt (windowGap ρ j f) :=
  align_vector ρ (State.onAlgebra_faithful h f) j f

end Gibbs.Recovery
