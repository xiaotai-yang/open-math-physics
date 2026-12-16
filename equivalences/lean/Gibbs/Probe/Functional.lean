import Gibbs.Probe.Dyad

/-! # Traces as linear functionals before normalization -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}

def test (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) :
    Op ((μ × μ) × ι) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => trace ((dyad (halfGibbs H) (halfGibbs H) ⊗ₖ ξ.mat) * turn h T)
    map_add' := fun A B => by rw [map_add,Matrix.mul_add,trace_add]
    map_smul' := fun a A => by rw [map_smul,Matrix.mul_smul,trace_smul]; rfl }

def vary (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (T : Op ((μ × μ) × ι)) :
    Op μ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => trace ((dyad A (halfGibbs H) ⊗ₖ ξ.mat) * turn h T)
    map_add' := fun A B => by rw [dyad_add,add_kronecker,Matrix.add_mul,trace_add]
    map_smul' := fun a A => by rw [dyad_scale,smul_kronecker,Matrix.smul_mul,trace_smul]; rfl }

lemma evaluate (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (X : Op ((μ × μ) × ι)) :
    test H ξ h X = trace ((dyad (halfGibbs H) (halfGibbs H) ⊗ₖ ξ.mat) * turn h X) := rfl

lemma varying (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (X : Op ((μ × μ) × ι)) (A : Op μ) :
    vary H ξ h X A = trace ((dyad A (halfGibbs H) ⊗ₖ ξ.mat) * turn h X) := rfl

lemma reflect (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (X : Op ((μ × μ) × ι)) :
    star (test H ξ h X) = test Hᴴ ξ h Xᴴ := by
  rw [evaluate,evaluate,←trace_conjTranspose,conjTranspose_mul,conjTranspose_kronecker,
    ξ.psd.isHermitian.eq,dyad_adj,half_adj,embed_star,trace_mul_comm]

end Gibbs.Probe
