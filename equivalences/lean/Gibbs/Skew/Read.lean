import Gibbs.Skew.Quadratic

/-! # Read the joint amplitude through the same pair of reduced states -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Rotation Detector
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {ρ : State ξ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {V : Reduction.Joint H G}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

lemma pure (a : Alignment.Pure ρ) (X : Op ξ) :
    trace (ρ.matᴴ * (X*ρ.mat)) = ρ.mean X := by
  rw [ρ.psd.isHermitian.eq,←Matrix.mul_assoc,trace_mul_comm _ ρ.mat,←Matrix.mul_assoc,
    a.idempotent]
  rfl

lemma mean (h : unitVec (vec Y)) (a : Alignment.Pure ρ)
    (e : Op ι →⋆ₐ[ℂ] Op (μ × κ)) (A : Op (ι × ξ)) :
    ((LocalError.restrict e h).prod ρ).mean A =
      trace ((vec Y ⊗ₖ ρ.mat)ᴴ * (extend e ξ A * (vec Y ⊗ₖ ρ.mat))) := by
  induction A using Remote.tensor_induction with
  | zero => rw [State.mean_zero,map_zero,Matrix.zero_mul,Matrix.mul_zero,trace_zero]
  | add A B i j => rw [State.mean_add,map_add,Matrix.add_mul,Matrix.mul_add,trace_add,i,j]
  | tensor X Z =>
    rw [State.prod_mean,extend_tensor,conjTranspose_kronecker,←mul_kronecker_mul,
      ←mul_kronecker_mul,trace_kronecker,pure a,LocalError.restrict,State.onAlgebra_mean,
      (renders_state h).mean]

lemma amplitude (h : unitVec (vec Y)) (a : Alignment.Pure ρ)
    (e : Op ι →⋆ₐ[ℂ] Op (μ × κ)) (A : Op (ι × ξ)) :
    matHsNorm (extend e ξ A * (vec Y ⊗ₖ ρ.mat)) = amp ((LocalError.restrict e h).prod ρ) A := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (nn _ _)).mp
  rw [amp_sq,wt,mean h a,map_mul,embed_star,matHsNorm_sq,matHsNormSq,matInner,
    conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc]

end Gibbs.Skew
