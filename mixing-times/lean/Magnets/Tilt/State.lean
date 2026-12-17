import Magnets.Tilt.Second
import Gibbs.Recovery.Canonical
import Gibbs.Quantum.Positive

/-! # Filtering with a Hermitian matrix -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}


/-- The trace of the unnormalized state is kept explicit. -/
structure Tilt (ρ : State μ) (F : Op μ) (z : ℝ) (ω : State μ) : Prop where
  pos : 0 < z
  herm : F.IsHermitian
  mat : (z:ℂ) • ω.mat = F * ρ.mat * F

lemma filter_state (ρ : State μ) (u : F.IsHermitian) (k : 0 < z)
    (e : ρ.mean (F*F) = (z:ℂ)) : ∃ ω, Tilt ρ F z ω := by
  have h : (F * ρ.mat * F).PosSemidef := by
    simpa only [u.eq] using ρ.psd.mul_mul_conjTranspose_same F
  have r : trace (((z⁻¹:ℝ):ℂ) • (F * ρ.mat * F)) = 1 := by
    rw [trace_smul,Matrix.mul_assoc,trace_mul_comm F,Matrix.mul_assoc,←State.mean,e,smul_eq_mul,←Complex.ofReal_mul,
      inv_mul_cancel₀ k.ne',Complex.ofReal_one]
  refine ⟨State.ofMatrix _ (psd_real_smul (by positivity) h) r,k,u,?_⟩
  rw [State.ofMatrix_mat,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ k.ne',
    Complex.ofReal_one,one_smul]

lemma Tilt.mean (h : Tilt ρ F z ω) (A : Op μ) :
    (z:ℂ) * ω.mean A = ρ.mean (F*A*F) := by
  rw [State.mean,←smul_eq_mul,←trace_smul,←Matrix.smul_mul,h.mat,Matrix.mul_assoc,
    Matrix.mul_assoc,trace_mul_comm F,Matrix.mul_assoc,State.mean,Matrix.mul_assoc]

lemma Tilt.normal (h : Tilt ρ F z ω) : ρ.mean (F*F) = (z:ℂ) := by
  simpa using (h.mean 1).symm

lemma Tilt.full (h : Tilt ρ F z ω) (k : ρ.Faithful) (m : F*G=1) : ω.Faithful := by
  intro i
  by_contra! u
  have e := le_antisymm u (ω.pos i)
  let A : Op μ := Matrix.single i i 1 * ω.Uᴴ
  have v : ω.mean (Aᴴ*A) = 0 := by
    simp only [A,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_single,star_one,
      Matrix.mul_assoc]
    rw [State.mean_diag]
    simp only [← Matrix.mul_assoc,State.star_mul_U,one_mul]
    simp [Matrix.mul_assoc,Matrix.single_apply,e]
  have r : ρ.mean ((A*F)ᴴ*(A*F)) = 0 := by
    rw [conjTranspose_mul,h.herm.eq,←Matrix.mul_assoc,Matrix.mul_assoc F,←h.mean,v,mul_zero]
  have a : A = 0 := by rw [← Matrix.mul_one A,←m,←Matrix.mul_assoc,Recovery.mean_square_zero k r,
    Matrix.zero_mul]
  have b := congrArg (fun B => B*ω.U) a
  simp only [A,Matrix.mul_assoc,State.star_mul_U,Matrix.mul_one,Matrix.zero_mul] at b
  simpa using congrArg (fun M => M i i) b

end Chiral
end Magnets
