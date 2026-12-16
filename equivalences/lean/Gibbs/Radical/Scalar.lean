import Gibbs.Radical.Path

/-! # Any real-linear reading of the path differentiates to the optimizer -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
lemma packet_read (ρ σ : State μ) (A : Op μ →ₗ[ℝ] ℝ) (g : μ → μ → ℝ) :
    A (packet ρ σ g) = ∑ j, ∑ i, g i j *
      A (σ.U * Matrix.single j i (star (ρ.overlap σ i j)) * ρ.Uᴴ) := by
  simp only [packet_sum,map_sum,map_smul,smul_eq_mul]

theorem slope (u : ρ.Faithful) (v : σ.Faithful) (A : Op μ →ₗ[ℝ] ℝ)
    (h : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun r => A (path ρ σ r))
      (weight s * A (ρ.optimizer σ (time s))) s := by
  have e : ρ.optimizer σ (time s) =
      packet ρ σ (fun i j => ρ.p i / State.denom (ρ.p i) (σ.p j) (time s)) := rfl
  rw [e]
  simp only [path,packet_read,Finset.mul_sum,←mul_assoc]
  exact HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ =>
    (coeff_slope (u i) (v j) h).mul_const _

def read (R Z : Op μ) : Op μ →ₗ[ℝ] ℝ where
  toFun Y := Skew.pair Z (R*Y)
  map_add' A B := by
    rw [Matrix.mul_add,Skew.pair,Skew.pair,Skew.pair,Matrix.mul_add,trace_add,Complex.add_re]
  map_smul' c A := by
    rw [RingHom.id_apply,Skew.pair,Skew.pair,mul_smul_comm,mul_smul_comm,
      trace_smul]
    exact Complex.smul_re c _

omit [DecidableEq μ] in
lemma read_apply (R Z Y : Op μ) : read R Z Y = Skew.pair Z (R*Y) := rfl

def lifted (R Z : Op μ) (f : Op κ →⋆ₐ[ℂ] Op μ) : Op κ →ₗ[ℝ] ℝ :=
  (read R Z).comp (f.toAlgHom.restrictScalars ℝ).toLinearMap

lemma lifted_apply (R Z : Op μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (Y : Op κ) :
    lifted R Z f Y = read R Z (f Y) := rfl

end Gibbs.Radical
