import Gibbs.Idle.Marginal

/-! # The extended input passes every idle Bell test -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation

lemma pin_fix (p : C.IsHermitian) (w : C ∈ unitary _) (g : Commute C S.mat) :
    pin C * vec (S.eval sqrt) = vec (S.eval sqrt) := by
  have b := commute _ w g sqrt
  have sq : C*C = 1 := by simpa only [p.eq] using (show C*Cᴴ = 1 from w.2)
  rw [pin,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,both,vec_action,transpose_transpose,
    b.eq,Matrix.mul_assoc,sq,Matrix.mul_one,←two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma copy_pin (A : Op μ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    tensorOp (leftOp μ κ) (leftOp μ κ) (pin A) = pin (leftOp μ κ A) := by
  rw [pin,pin,both,both,map_smul,map_add,map_one,tensor_test,RealForm.left A]

theorem start (w : Copy H K φ) (g : z.val ∉ H.sites.map φ) (ρ : State (H.Space × κ)) :
    (Lift.initial (input w.incl ρ)).mean (leftOp (Block K) κ (1-test z)) = 0 := by
  have b (j : Axis) := pin_fix (embed_hermitian (leftOp K.Space κ) (onsite_hermitian _ (z,j)))
    (Pulse.unit κ z (some j)) (tracial w g j ρ)
  rw [(Lift.start _).read,Lift.double_test,map_sub,map_one,test,map_mul,copy_pin,copy_pin,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,b 0,b 2,sub_self,Matrix.mul_zero,trace_zero]


end Gibbs.Idle
