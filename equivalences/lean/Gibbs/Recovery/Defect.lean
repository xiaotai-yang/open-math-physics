import Gibbs.Recovery.Compression

/-! # Completing the contraction to a map preserving all input traces -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}

lemma Unchanged.star (h : Unchanged f j W) : Unchanged f j Wᴴ := by
  intro A
  apply Commute.star_left
  rw [← map_star,← map_star]
  exact h _

def deficit (f : Op κ →⋆ₐ[ℂ] Op μ) (W : Op μ) := 1 - compress f (W * Wᴴ)

lemma deficit_trace (f : Op κ →⋆ₐ[ℂ] Op μ) (W : Op μ) (A : Op κ) :
    trace (deficit f W * A) = trace A - trace (Wᴴ * f A * W) := by
  rw [deficit,Matrix.sub_mul,one_mul,trace_sub,compress_trace,trace_mul_cycle Wᴴ]

lemma deficit_pos
    (h : ∀ A, trace ((f A * W)ᴴ * (f A * W)) ≤ trace (Aᴴ*A)) :
    (deficit f W).PosSemidef := by
  apply psd_of_pairings
  intro A a
  obtain ⟨B,rfl⟩ := CKG.psd_factor a
  rw [deficit_trace,sub_nonneg,map_mul,embed_star]
  have u := h B
  rw [conjTranspose_mul] at u
  simp only [Matrix.mul_assoc] at u ⊢
  exact u

lemma deficit_comm (h : Unchanged f j W) (A : Op ι) :
    Commute (deficit f W) (j A) :=
  (Commute.one_left _).sub_left (compress_commutes f ((h A).mul_left (h.star A)))

section
local instance : CStarAlgebra (Op κ) where

lemma positive_factor {G : Op κ} (h : G.PosSemidef) :
    ∃ Z : Op κ, Z * Zᴴ = G ∧ ∀ A, Commute G A → Commute Z A := by
  refine ⟨CFC.sqrt G,?_,fun A c => ?_⟩
  · rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self G h.nonneg]
  · erw [CFC.sqrt_eq_cfc (a := G)]
    exact c.cfc_nnreal _

end

lemma completion [Nonempty μ] [Nonempty κ] (u : Unchanged f j W)
    (h : (deficit f W).PosSemidef) :
    ∃ V, Unchanged f j V ∧ ∀ A, trace (Wᴴ * f A * W + Vᴴ * f A * V) = trace A := by
  obtain ⟨t,p,r⟩ := trace_ratio f
  have c : (0:ℂ) ≤ ↑(t⁻¹) := Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr p.le,rfl⟩
  obtain ⟨Z,z,q⟩ := positive_factor (h.smul c)
  refine ⟨f Z,fun A => (q _ ((deficit_comm u A).smul_left _)).map f,fun A => ?_⟩
  rw [trace_add,trace_mul_cycle (f Z)ᴴ,← embed_star,← map_mul,← map_mul,r,z,
    Matrix.smul_mul,trace_smul, smul_eq_mul,← mul_assoc,Complex.ofReal_inv,
    mul_inv_cancel₀ (by exact_mod_cast p.ne'),one_mul,deficit_trace]
  abel

end Gibbs.Recovery
