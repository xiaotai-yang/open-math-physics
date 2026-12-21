import JointAreaLaws.Shadow.Exponential
import JointAreaLaws.Shadow.Log
import JointAreaLaws.Field.Shift

/-! Local log-partition functions are computable with controlled loss without a supplied eigenbasis. A scalar exponential is recovered on a one-dimensional register. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Stitch
variable {I : Type} {G : Gauge I} {X : I → Type} [∀ i,Fintype (X i)]
    [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]
    {S : Shape G X} {A : ∀ i,Op (X i)} {b x : I → ℝ}

theorem positive {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A : Op X}
    (h : A.IsHermitian) : 0 < (Gibbs.partition A).re := by
  have hi := (Energy.ofHermitian _ h).partition_mat
  rw [Energy.ofHermitian_mat] at hi
  rw [hi,Complex.ofReal_re];exact (Energy.ofHermitian _ h).Z_pos

theorem lower_partition {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A : Op X}
    (h : A.IsHermitian) : (Gibbs.partition A).re⁻¹ ≤ exp ‖A‖ := by
  have hl := pressure_lipschitz (show (0:Op X).IsHermitian from isHermitian_zero) h
  rw [Field.pressure_zero,sub_zero,pressure] at hl
  rw [← log_le_iff_le_exp (inv_pos.mpr (positive h)),log_inv]
  linarith [log_nonneg (Kernel.dim_one X)]

theorem Grid.pressure (h : Grid S S A) (ha : ∀ i,(A i).IsHermitian)
    (hb : ∀ i,‖A i‖ ≤ b i) (hm : Moderate G.w (fun i => Real.exp (b i))) :
    Acc G fun i => Stitch.pressure (A i) := by
  have he := h.neg.exp (b := b) (fun i => by rw [norm_neg];exact hb i) hm
  exact he.trace.re.log (fun i => positive (ha i))
    (hm.mono fun i => (lower_partition (ha i)).trans (exp_le_exp.mpr (hb i)))

theorem Acc.exp (h : Acc G x) (hb : ∀ i,|x i| ≤ b i)
    (hm : Moderate G.w (fun i => Real.exp (b i))) :
    Acc G fun i => Real.exp (x i) := by
  let S := Shape.fixed G (Fintype.equivFin Unit)
  have hi : S.index (fun _ => ()) := Calc.const G.C ((Fintype.equivFin Unit) ()).val
  let P (i : I) := (x i:ℂ) • (1:Op Unit)
  have hp : Grid S S P := (Grid.one S).times h
  have he (i) : ‖P i‖ ≤ b i := by simpa [P,norm_smul] using hb i
  apply ((hp.exp he hm).get hi hi).re.congr
  intro i
  have hu := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Op Unit) (x i)
  rw [← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at hu
  change (NormedSpace.exp (P i) () ()).re = _
  unfold P
  rw [show (x i:ℂ) • (1 : Op Unit) = x i • (1 : Op Unit) by ext; simp [Complex.real_smul]]
  erw [← hu]
  change ((Real.exp (x i)) • ((1 : Op Unit) () ())).re = _
  simp only [Matrix.one_apply_eq,Complex.real_smul,mul_one,Complex.ofReal_re]


end JointAreaLaws.Shadow
