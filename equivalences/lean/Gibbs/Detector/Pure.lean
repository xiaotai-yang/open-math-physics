import Gibbs.Detector.Consequences

/-! # An observable of zero expectation takes a pure state to its orthogonal complement -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

lemma Select.orthogonal (q : Select σ A τ) (u : Pure σ) (v : σ.mean A = 0)
    (p : 0 < amp σ A) : wt τ σ.mat = 0 := by
  have h := q σ.mat
  have t : σ.mean (Aᴴ * (σ.mat * A)) = 0 := by
    rw [State.mean,←Matrix.mul_assoc,trace_mul_comm _ (σ.mat*A)]
    have e := u.collapse A
    rw [v,zero_smul] at e
    rw [←Matrix.mul_assoc,e,zero_mul,trace_zero]
  rw [wt,t,Complex.zero_re] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos p 2).ne'

lemma pure_bound (p : 0 < δ) (u : Pure σ) (v : σ.mean A = 0)
    (w : ∀ τ : State μ, wt τ H ≤ δ → wt τ (1-σ.mat) ≤ wt σ (1-σ.mat) + 1/4) :
    amp σ A ≤ δ⁻¹ * amp σ (H*A) := by
  by_contra! g
  have k := lt_of_le_of_lt (mul_nonneg (inv_pos.mpr p).le (nn _ _)) g
  obtain ⟨τ,q⟩ := select k
  have r := w τ (q.energy k ((inv_mul_le_iff₀ p).mp g.le))
  have e : wt σ σ.mat = 1 := by rw [wt,hit u,Complex.one_re]
  rw [complement,complement,q.orthogonal u v k,e] at r
  norm_num at r

end Gibbs.Detector
