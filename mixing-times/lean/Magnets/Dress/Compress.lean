import Magnets.Dress.Params

/-! # Exact identities on the approximate vacuum -/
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

namespace Dress
variable (p : Algebra H V W P L B C) (g : Size v H V W P L B C δ m)


lemma self_real (δ : ℝ) : IsSelfAdjoint (δ:ℂ) := by simp [IsSelfAdjoint]

include p

omit [DecidableEq μ] in
lemma Algebra.series_herm (δ : ℝ) : (series H V W δ).IsHermitian :=
  (p.h.add (p.first.smul (self_real _))).add (p.second.smul ((self_real _).pow _))

lemma Algebra.res_herm (v : Gate μ) (δ : ℝ) : (residual v H V W B C δ).IsHermitian := by
  have e : (turn v (series H V W δ)).IsHermitian := by
    rw [IsHermitian,←turn_star,(p.series_herm _).eq]
  exact (e.sub p.h).sub ((p.b.smul ((self_real _).pow _)).add
    (p.c.smul ((self_real _).pow _)))

lemma Algebra.act (δ : ℝ) :
    series H V W δ * guess P L δ =
      (δ:ℂ)^2 • ((W - V*L)*P) - (δ:ℂ)^3 • (W*L*P) := by
  simp only [series,guess,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,smul_mul_assoc,
    mul_smul_comm,←Matrix.mul_assoc,p.zero,p.cancel]
  module

lemma Algebra.value (δ : ℝ) :
    (guess P L δ)ᴴ * (series H V W δ * guess P L δ) =
      P * target B C δ * P + (δ:ℂ)^4 • (P*L*W*L*P) := by
  rw [p.act δ,guess,conjTranspose_sub,conjTranspose_smul,conjTranspose_mul,p.proj.herm.eq,
    p.left.eq,(self_real _).star_eq,target,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,
    mul_smul_comm,smul_mul_assoc,smul_mul_assoc,←p.two,←p.three]
  simp only [Matrix.sub_mul,Matrix.mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc]
  module

lemma Algebra.compressed (v : Gate μ) (δ : ℝ) :
    P * residual v H V W B C δ * P =
    let E := miss v P L δ
    let A := series H V W δ
    let Y := A * guess P L δ
    Eᴴ * Y + Yᴴ * E + Eᴴ * A * E + (δ:ℂ)^4 • (P*L*W*L*P) := by
  have a : P * turn v (series H V W δ) * P =
      (v.valᴴ * P)ᴴ * (series H V W δ * (v.valᴴ * P)) := by
    rw [conjTranspose_mul,p.proj.herm.eq,conjTranspose_conjTranspose,turn_eq]
    simp only [Matrix.mul_assoc]
  rw [residual,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc P H,p.zero,Matrix.mul_zero,sub_zero,a]
  have e : v.valᴴ * P = guess P L δ + miss v P L δ := by rw [miss,add_sub_cancel]
  rw [e,conjTranspose_add,Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,p.value]
  dsimp only
  rw [conjTranspose_mul,(p.series_herm δ).eq]
  simp only [Matrix.mul_add,Matrix.mul_assoc]
  abel

end Dress
end Chiral
end Magnets
