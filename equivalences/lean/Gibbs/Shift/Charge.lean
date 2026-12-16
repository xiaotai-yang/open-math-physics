import Gibbs.Shift.Parseval

/-! # The full inverse-weighted row cost is at most the trace of the correction -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma compressed (p : D.PosDef) (k : 0 ≤ G) (u : G ≤ D) :
    G * D⁻¹ * G ≤ G := by
  let V := D⁻¹ * G
  have z : D*V = G := by
    rw [show V = D⁻¹*G from rfl,←Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp p.isUnit),one_mul]
  have a := Matrix.nonneg_iff_posSemidef.mp k
  have e : Vᴴ*G=G*V := by
    dsimp [V]
    rw [conjTranspose_mul,a.isHermitian.eq,p.inv.isHermitian.eq,Matrix.mul_assoc]
  have l := add_nonneg ((Matrix.le_iff.mp u).conjTranspose_mul_mul_same V).nonneg
    (a.conjTranspose_mul_mul_same (1-V)).nonneg
  rw [Matrix.mul_assoc,Matrix.sub_mul,z,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,
    conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,one_mul,Matrix.sub_mul,
    ←Matrix.mul_assoc Vᴴ G V,e] at l
  rw [←sub_nonneg,Matrix.mul_assoc]
  change 0 ≤ G-G*V
  exact l.trans_eq (by abel)

lemma inverse (p : L.mat.PosDef) :
    L.toBasis L.mat⁻¹ = Matrix.diagonal fun i => (((L.E i)⁻¹:ℝ):ℂ) :=
  by simpa [Loewner.resolvent,line,mix] using Levels.inverse p (Set.right_mem_Icc.mpr zero_le_one)

end Gibbs.Shift
