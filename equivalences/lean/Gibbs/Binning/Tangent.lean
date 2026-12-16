import Gibbs.GramLine.Physical

/-! # A supporting affine map for matrix squares -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


variable {E : Set ℝ} {A : Op μ}

def tangent (A : Op μ) : Op μ →ₗ[ℝ] Op μ where
  toFun X := Aᴴ * X + Xᴴ * A
  map_add' X Y := by rw [Matrix.mul_add,conjTranspose_add,Matrix.add_mul];abel
  map_smul' c X := by
    simp only [Matrix.mul_smul,conjTranspose_smul,star_trivial,Matrix.smul_mul,
      smul_add,RingHom.id_apply]

def affineAt (A X : Op μ) := tangent A X - Aᴴ*A

omit [DecidableEq μ] in
lemma below (A X : Op μ) : affineAt A X ≤ Xᴴ*X := by
  rw [←sub_nonneg,show Xᴴ*X-affineAt A X = (X-A)ᴴ*(X-A) by
    change Xᴴ*X - (Aᴴ*X + Xᴴ*A - Aᴴ*A) = _
    rw [conjTranspose_sub]
    noncomm_ring]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

lemma affine_int {f : ℝ → Op μ} (h : Integrable f) (s : volume E ≠ ⊤) (A : Op μ) :
    IntegrableOn (fun t => affineAt A (f t)) E :=
  ((tangent A).toContinuousLinearMap.integrable_comp h.integrableOn).sub
    (integrableOn_const s)

lemma above {f : ℝ → Op μ} (h : Integrable f) (s : volume E ≠ ⊤) (p : volume.real E ≤ 1)
    (k : (∫ t in E, f t) = A) : Aᴴ * A ≤ ∫ t in E, affineAt A (f t) := by
  let L := (tangent A).toContinuousLinearMap
  have q := L.integrable_comp (h.integrableOn (s:=E))
  change _ ≤ ∫ t in E, L (f t) - Aᴴ*A
  rw [integral_sub q (integrableOn_const s),L.integral_comp_comm h.integrableOn,k,
    setIntegral_const]
  change _ ≤ Aᴴ*A + Aᴴ*A - _
  rw [le_sub_iff_add_le,add_le_add_iff_left]
  exact smul_le_of_le_one_left (posSemidef_conjTranspose_mul_self A).nonneg p

end Gibbs.Binning
