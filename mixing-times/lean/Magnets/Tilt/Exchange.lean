import Magnets.Tilt.State
import Gibbs.Interfaces.Entropy

/-! # Exchanging the two sides of the square root of a filtered density matrix -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}


lemma exchange_entropy (x : A*Aᴴ = ω.mat) :
    ∃ τ : State μ, τ.mat = Aᴴ*A ∧ τ.negEntropy = ω.negEntropy := by
  open CkgGap in
  have v := vnEntropy_mul_conjTranspose_eq_conjTranspose_mul A
  have r : trace (Aᴴ*A) = 1 := by rw [trace_mul_comm,x,ω.trace_mat]
  let τ := State.ofMatrix _ (posSemidef_conjTranspose_mul_self A) r
  have y : τ.mat = Aᴴ*A := State.ofMatrix_mat _ _ _
  refine ⟨τ,y,neg_injective (G := ℝ) ?_⟩
  change τ.vonNeumann = ω.vonNeumann
  rw [State.vonNeumann_eq,State.vonNeumann_eq]
  exact (CkgGap.vnEntropy_congr _ _ y).trans
    (v.symm.trans (CkgGap.vnEntropy_congr _ _ x))

lemma Tilt.dual (h : Tilt ρ F z ω) : ∃ τ : State μ,
    (z:ℂ) • τ.mat = ρ.eval sqrt * (F*F) * ρ.eval sqrt ∧ τ.negEntropy = ω.negEntropy := by
  let A := ((√z)⁻¹:ℝ) • (F * ρ.eval sqrt)
  have f : A = (((√z)⁻¹:ℝ):ℂ) • (F * ρ.eval sqrt) := by rw [Complex.coe_smul];rfl
  have u : (√z)⁻¹ * (√z)⁻¹ = z⁻¹ := by
    rw [←mul_inv,Real.mul_self_sqrt h.pos.le]
  have g : A*Aᴴ = ω.mat := by
    rw [f,conjTranspose_smul,conjTranspose_mul,h.herm.eq,ρ.sqrt_hermitian.eq,
      Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul,
      ←Complex.ofReal_mul,u,←Matrix.mul_assoc,Matrix.mul_assoc F,ρ.sqrt_square,
      ←h.mat,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ h.pos.ne',
      Complex.ofReal_one,one_smul]
  obtain ⟨τ,e,m⟩ := exchange_entropy g
  refine ⟨τ,?_,m⟩
  rw [e,f,conjTranspose_smul,conjTranspose_mul,h.herm.eq,ρ.sqrt_hermitian.eq,
    Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul (((√z)⁻¹:ℝ):ℂ),
    ←Complex.ofReal_mul,u,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ h.pos.ne',
    Complex.ofReal_one,one_smul]
  simp only [Matrix.mul_assoc]

lemma root_inverse (k : ρ.Faithful) :
    ρ.eval sqrt * ρ.eval Inv.inv * ρ.eval sqrt = 1 := by
  rw [frame_mul,frame_mul,State.eval]
  have g (i : μ) : √(ρ.p i)*(ρ.p i)⁻¹*√(ρ.p i) = 1 := by
    rw [mul_right_comm,Real.mul_self_sqrt (ρ.pos _),mul_inv_cancel₀ (k i).ne']
  simp [g]

end Chiral
end Magnets
