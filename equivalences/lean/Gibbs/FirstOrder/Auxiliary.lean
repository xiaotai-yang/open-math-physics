import Gibbs.FirstOrder.Native

/-! # Adjoin a pure density as a fixed Hilbert–Schmidt factor -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}

variable {ρ : State ι}

omit [DecidableEq ν] [DecidableEq ξ] in
lemma pair_norm (h : Alignment.Pure ρ) (P : Matrix ν ξ ℂ) :
    matHsNorm (P ⊗ₖ ρ.mat) = matHsNorm P := by
  rw [matHsNorm,matHsNorm,matHsNormSq,matHsNormSq,matInner,matInner,
    conjTranspose_kronecker,←mul_kronecker_mul,ρ.psd.isHermitian.eq,h.idempotent,
    trace_kronecker,State.trace_mat,mul_one]

omit [DecidableEq ξ] [Fintype ξ] in
lemma left (D : Op ν) (P : Matrix ν ξ ℂ) (S : Op ι) :
    leftOp ν ι D * (P ⊗ₖ S) = (D*P) ⊗ₖ S := by
  rw [left_test,←mul_kronecker_mul,Matrix.one_mul]

omit [DecidableEq ξ] [Fintype ξ] in
lemma dev_tensor (D : Op ν) (P Q : Matrix ν ξ ℂ) (S : Op ι) (E : Op ν) :
    dev (leftOp ν ι D) (P ⊗ₖ S) (Q ⊗ₖ S) (leftOp ν ι E) = dev D P Q E ⊗ₖ S := by
  rw [dev,left,left,left,dev]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [sub_mul]

omit [DecidableEq ξ] in
lemma error_tensor (h : Alignment.Pure ρ) (D : Op ν) (P Q : Matrix ν ξ ℂ) (E : Op ν) :
    error (leftOp ν ι D) (P ⊗ₖ ρ.mat) (Q ⊗ₖ ρ.mat) (leftOp ν ι E) = error D P Q E := by
  rw [error,left,dev_tensor,pair_norm h,pair_norm h]
  rfl

end Gibbs.FirstOrder
