import Gibbs.Probe.Detection

/-! # Precompose the trace test with an embedded doubled operator -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W Z : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {M : Sample d} {V₀ : Interaction d}
  {w : Vacuum (D.pair G)} {U₀ : Op (D.V Λ × G.V Λ)}

def after (F : Op μ →L[ℂ] ℂ) (X : Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ) :
    Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => F (X*e A)
    map_add' := fun A B => by rw [map_add e,Matrix.mul_add,map_add]
    map_smul' := fun a A => by rw [map_smul e,Matrix.mul_smul,map_smul]; rfl }

lemma after_apply (F : Op μ →L[ℂ] ℂ) (X : Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (A : Op ι) :
    after F X e A = F (X*e A) := rfl

lemma difference_map (i : S ⊆ Λ) (A B : Op (Bits S)) :
    sites i (Parent.difference A B) = Parent.difference (localOp i A) (localOp i B) := by
  rw [Parent.difference,Parent.difference,map_sub,sites,Alignment.both,left_test,
    right_test,tensor_test,tensor_test,map_one,RealForm.localOp,left_test,right_test]

end Gibbs.Probe
