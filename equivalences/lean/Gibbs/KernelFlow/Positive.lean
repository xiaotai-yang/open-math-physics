import Gibbs.KernelFlow.Compression

/-! # The gradient test for the denominator is between zero and the identity -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

lemma upper (q : (Y*Yᴴ).PosDef) (Z : Matrix μ κ ℂ) (t : Segment) :
    ((t:ℝ):ℂ) • ((Z*Yᴴ) * resolvent (Y*Yᴴ) t * (Z*Yᴴ)ᴴ) ≤ Z*Zᴴ := by
  have l : ((t:ℝ):ℂ) • (Y*Yᴴ) ≤ Loewner.line (Y*Yᴴ) t :=
    le_add_of_nonneg_left (Envelope.scale (sub_nonneg.mpr t.property.2) zero_le_one)
  have b := sandwich Z (squeeze t.property.1 (good q t.property) l)
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc,Loewner.resolvent] using b

lemma gradient_nn (p : D.PosDef) (q : S.PosDef) (A : Op μ) :
    0 ≤ gradient D S A := by
  rw [gradient,←map_zero (average (E:=Op μ))]
  apply compare
  intro t
  rw [ContinuousMap.zero_apply,at_time p q]
  have v := (floor_pos q t.property).posSemidef.mul_mul_conjTranspose_same A
  have w := Matrix.nonneg_iff_posSemidef.mp (Envelope.scale t.property.1 v.nonneg)
  have y := w.mul_mul_conjTranspose_same (resolvent D t)
  rw [(floor_pos p t.property).isHermitian.eq] at y
  exact y.nonneg

lemma gradient_le (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (l : Z*Zᴴ ≤ D) :
    gradient D (Y*Yᴴ) (Z*Yᴴ) ≤ 1 := by
  apply le_trans _ (Levels.normalize p).le
  rw [gradient,formula (invertible p) (invertible p)]
  apply compare
  intro t
  rw [at_time p q,ContinuousMap.mul_apply,ContinuousMap.mul_apply,place_at,kernel_at (invertible p)]
  have h := sandwich (resolvent D t) ((upper q Z t).trans l)
  rwa [(floor_pos p t.property).isHermitian.eq] at h

end Gibbs.KernelFlow
