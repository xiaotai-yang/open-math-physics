import Gibbs.Marginals.Signs

/-! # A supporting linear functional for the quadratic deficit -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B : Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
open Feedback

def linear (A X : Op μ) : Op μ →ₗ[ℝ] ℝ where
  toFun Y := m A X Y
  map_add' := m_add A X
  map_smul' r Y := by
    rw [RingHom.id_apply,smul_eq_mul,←Complex.coe_smul]
    exact m_scale A X Y r

def support (η : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (X : Op κ) : Op κ →ₗ[ℝ] ℝ where
  toFun Y := linear (η.onAlgebra f).mat X Y -
      ((linear η.mat (f X)).comp (f.toAlgHom.restrictScalars ℝ).toLinearMap) Y
  map_add' U V := by rw [map_add,map_add]; ring
  map_smul' c U := by rw [map_smul,map_smul,smul_sub,RingHom.id_apply]

lemma support_apply (η : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (X Y : Op κ) :
    support η f X Y = m (η.onAlgebra f).mat X Y - m η.mat (f X) (f Y) := rfl

lemma scale (A X : Op μ) (t : ℝ) :
    m A ((t:ℂ) • X) ((t:ℂ) • X) = t^2 * m A X X := by
  rw [m_scale,sym,m_scale,sq,mul_assoc]

lemma convex {η : State μ} {K P : Op κ} (h : η.Faithful)
    (x : K.IsHermitian) (y : P.IsHermitian) (u : ‖K‖ ≤ 1) (v : ‖P‖ ≤ 1)
    (e : support η f K K ≤ support η f K P) :
    shortfall η f K ≤ shortfall η f P := by
  have w : ((↑(1/2:ℝ):ℂ) • (K-P)).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,(x.sub y).eq,Complex.star_def,Complex.conj_ofReal]
  have b : ‖(↑(1/2:ℝ):ℂ) • (K-P)‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [norm_sub_le K P]
  have r := monotone f h w b
  rw [map_smul,map_sub,scale,scale,m_diff,m_diff] at r
  rw [support_apply,support_apply] at e
  unfold shortfall
  linarith

end Gibbs.Marginals


