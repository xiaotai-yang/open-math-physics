import Gibbs.Cross.Return
import Gibbs.Triple.Failure

/-! # Two holomorphic matrix slots for an unnormalized Gibbs test -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}

def dyad (A B : Op μ) := Alignment.vec A * (Alignment.vec Bᴴ)ᴴ

omit [Fintype μ] [DecidableEq μ] in
lemma dyad_adj (A B : Op μ) : (dyad A B)ᴴ = dyad Bᴴ Aᴴ := by
  rw [dyad,dyad,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose]

omit [DecidableEq μ] in
lemma dyad_trace (A B : Op μ) : trace (dyad A B) = trace (B*A) := by
  rw [dyad,trace_mul_comm,vec_inner,conjTranspose_conjTranspose]

omit [Fintype μ] [DecidableEq μ] in
lemma dyad_add (A B P : Op μ) : dyad (A+B) P = dyad A P + dyad B P := by
  rw [dyad,dyad,dyad,show Alignment.vec (A+B) = Alignment.vec A + Alignment.vec B from rfl,Matrix.add_mul]

omit [Fintype μ] [DecidableEq μ] in
lemma dyad_scale (A B : Op μ) (z : ℂ) : dyad (z • A) B = z • dyad A B := by
  rw [dyad,dyad,show Alignment.vec (z • A) = z • Alignment.vec A from rfl,Matrix.smul_mul]

omit [DecidableEq μ] in
lemma dyad_tensor (A B P Q : Op μ) :
    (P ⊗ₖ Q) * dyad A B = dyad (P*A*Qᵀ) B := by
  rw [dyad,dyad,←Matrix.mul_assoc,vec_action]

lemma half_adj (H : Op μ) : halfGibbs Hᴴ = (halfGibbs H)ᴴ := by
  rw [halfGibbs,halfGibbs,←Matrix.exp_conjTranspose,conjTranspose_smul]
  simp

lemma dyad_partition (H : Op μ) : trace (dyad (halfGibbs H) (halfGibbs H)) = partition H := by
  rw [dyad_trace,half_sq,partition]

end Gibbs.Probe
