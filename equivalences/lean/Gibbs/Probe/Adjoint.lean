import Gibbs.Probe.Cost

/-! # Adjoint perturbations obey the same interaction bounds -/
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

def mirror (V : Interaction d) : Interaction d := fun X => (V X)ᴴ

lemma mirrored_range (h : RangeOn Λ V₀ R) : RangeOn Λ (mirror V₀) R := by
  intro X i c
  apply h X i
  intro e
  exact c (by rw [mirror,e,conjTranspose_zero])

lemma mirrored_incident (h : Incident Λ V₀ ε) : Incident Λ (mirror V₀) ε := by
  intro x i
  simpa only [mirror,l2_opNorm_conjTranspose] using h x i

lemma mirrored_total (V : Interaction d) (Λ : Region d) :
    total Λ (mirror V) = (total Λ V)ᴴ := by
  rw [total,total,conjTranspose_sum]
  refine sum_congr rfl fun X i => ?_
  rw [term_eq (mem_supports.mp i).2,term_eq (mem_supports.mp i).2,mirror,embed_star]

lemma mirrored (M : Sample d) (V : Interaction d) :
    Cross.perturbed M (mirror V) = (Cross.perturbed M V)ᴴ := by
  rw [Cross.perturbed,Cross.perturbed,mirrored_total,conjTranspose_add,M.herm.total.eq]

end Gibbs.Probe
