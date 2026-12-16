import Gibbs.Purity.Amplification

/-! # The accepted substate is bounded above by a product -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {α ν : Type*} [Fintype α] [DecidableEq α] [Fintype ν] [DecidableEq ν]
  {P : Op α} {T : Matrix α μ ℂ} {σ : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {r : Op ι →⋆ₐ[ℂ] Op α}

lemma Compression.accepts_lift (k : Compression f r σ P T)
    {A : Op (ι × ν)} {B : Op ν}
    (z : leftOp α ν P * levels ν r A * leftOp α ν P = P ⊗ₖ B)
    (a : A.PosSemidef) :
    (accepts P T ⊗ₖ B - leftOp μ ν (accepts P T) * levels ν f A *
      leftOp μ ν (accepts P T)).PosSemidef := by
  let W := T ⊗ₖ (1 : Op ν)
  have s := (k.positive_lift a).conjTranspose_mul_mul_same (leftOp α ν P * W)
  have t : Wᴴ * leftOp α ν P * W = leftOp μ ν (accepts P T) := by
    rw [left_test,left_test,accepts,show W = _ from rfl,conjTranspose_kronecker,
      conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]
  have v : Wᴴ * (P ⊗ₖ B) * W = accepts P T ⊗ₖ B := by
    unfold W
    rw [accepts,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      ← mul_kronecker_mul,one_mul,mul_one]
  rw [← v,← z,← t]
  rw [conjTranspose_mul,(k.proj.embed _).herm.eq,Matrix.mul_sub,Matrix.sub_mul] at s
  simpa only [W,Matrix.mul_assoc] using s

lemma Compression.dominate (k : Compression f r σ P T)
    (ω : State (μ × ν)) {A : Op (ι × ν)} (a : A.PosSemidef) :
    (ω.mean (leftOp μ ν (accepts P T) * levels ν f A * leftOp μ ν (accepts P T))).re ≤
      ((σ.prod (ω.onAlgebra (rightOp μ ν))).mean A).re := by
  obtain ⟨B,b,z⟩ := k.slice A
  have s := (k.failed.kronecker (b.pos a)).add (k.accepts_lift z a)
  rw [← add_sub_assoc,← add_kronecker,sub_add_cancel,← right_test] at s
  have e := (Complex.nonneg_iff.mp (ω.mean_nonneg s)).1
  rw [State.mean_diff,Complex.sub_re] at e
  rw [b.mean,State.onAlgebra_mean]
  exact sub_nonneg.mp e

end Purity
end Gibbs
