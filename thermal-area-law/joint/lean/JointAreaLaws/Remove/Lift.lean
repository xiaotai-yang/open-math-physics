import JointAreaLaws.Wiring.Regimes
import JointAreaLaws.Decode.Extra

/-! Adding spectator coordinates changes the partition function by their cardinality. Normalized half powers and inserted quarter powers both acquire the same inverse square-root factor. -/
noncomputable section
namespace JointAreaLaws.Remove
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {E : Energy X} {F : Energy Z} {e : Z ≃ X × Y} {z w : ℂ}

def factor (Y : Type) [Fintype Y] := exp (-(log (Fintype.card Y)/2))

theorem factor_pos (Y : Type) [Fintype Y] : 0 < factor Y := exp_pos _

theorem factor_sq (Y : Type) [Fintype Y] [Nonempty Y] :
    factor Y * factor Y * Fintype.card Y = 1 := by
  rw [factor,← exp_add,show -(log (Fintype.card Y)/2) + -(log (Fintype.card Y)/2) =
    -log (Fintype.card Y) by ring,exp_neg,exp_log (by positivity),inv_mul_cancel₀ (by positivity)]

theorem factor_c (Y : Type) [Fintype Y] [Nonempty Y] :
    (factor Y:ℂ) * factor Y * Fintype.card Y = 1 := by exact_mod_cast factor_sq Y

def lift (e : Z ≃ X × Y) (M : Op X) := (factor Y:ℂ) • onFactor e M

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem trace_factor (e : Z ≃ X × Y) (M : Op X) :
    trace (onFactor e M) = trace M * Fintype.card Y := by
  change trace (renameOp e (M ⊗ₖ (1:Op Y))) = _
  rw [Loop.trace_rename,trace_kronecker,trace_one]

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem lift_star (e : Z ≃ X × Y) (M : Op X) : (lift e M)ᴴ = lift e Mᴴ := by
  rw [lift,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,← embed_star];rfl

omit [Nonempty X] [Nonempty Z] in
theorem lift_trace (e : Z ≃ X × Y) (M N : Op X) :
    trace (lift e M * lift e N) = trace (M*N) := by
  rw [lift,lift,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← map_mul,trace_smul,
    smul_eq_mul,trace_factor,mul_left_comm _ (trace _),factor_c,mul_one]

omit [Nonempty X] [Nonempty Z] in
theorem lift_norm (e : Z ≃ X × Y) (M : Op X) : matHsNorm (lift e M) = matHsNorm M := by
  rw [matHsNorm,matHsNorm,matHsNormSq,matHsNormSq,matInner,matInner,lift_star,lift_trace]

variable (h : F.mat = onFactor e E.mat)
include h

omit [Nonempty Y] in
theorem partition : F.Z = E.Z * Fintype.card Y := by
  rw [Lower.pressure_trace,Lower.pressure_trace,h,Decode.exp_factor,trace_factor]
  simp

theorem log_partition : log F.Z = log E.Z + log (Fintype.card Y) := by
  rw [partition h,log_mul E.Z_pos.ne' (by positivity)]

theorem scale : scalar F = scalar E * factor Y := by
  rw [Rates.scalar,Rates.scalar,factor,log_partition h,← exp_add];congr 1;ring

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem evolution (z : ℂ) : heat F z = onFactor e (heat E z) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op X)
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op Z)
  rw [heat,heat,h,← map_smul]
  exact (NormedSpace.map_exp (onFactor e)
    (onFactor e).toLinearMap.continuous_of_finiteDimensional _).symm

theorem normalized (M : Op X) : normed F (onFactor e M) = lift e (normed E M) := by
  rw [normed,normed,lift,map_smul,smul_smul,scale h,Complex.ofReal_mul,mul_comm]

theorem half : cp F.gibbs (1/2) = lift e (cp E.gibbs (1/2)) := by
  have hv (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (H : Energy T) :
      cp H.gibbs (1/2) = normed H (heat H (1/2)) := by
    rw [← Perturb.flow_half,Perturb.flow_eq,normed,Rates.scalar];norm_num;ring_nf
  rw [hv,hv,evolution h,normalized h]

theorem inserted (hz : z.re = 1/4) (M : Op X) :
    exactWord F z (onFactor e M) = lift e (exactWord E z M) := by
  rw [exactWord,exactWord,cp_from_heat,cp_from_heat,phase_cancel F hz,phase_cancel E hz,
    evolution h,← embed_star,← map_mul,← map_mul,normalized h]

theorem front (hz : z.re = 1/4) (M N : Op X) :
    side F z (onFactor e M) (onFactor e N) = lift e (side E z M N) := by
  rw [side,side,inserted h hz,lift,lift,map_mul,Matrix.mul_smul]

theorem trace_target (hz : z.re = 1/4) (hw : w.re = 1/4) (M N V W : Op X) :
    target F z w (onFactor e M) (onFactor e N) (onFactor e V) (onFactor e W) =
      target E z w M N V W := by
  rw [target,target,front h hz,front h hw,lift_trace]


end JointAreaLaws.Remove
