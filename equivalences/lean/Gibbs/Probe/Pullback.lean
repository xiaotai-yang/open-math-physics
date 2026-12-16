import Gibbs.Probe.Action
import Gibbs.Probe.Price

/-! # Embedding an open doubled test in the prepared lattice -/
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
variable {Ω : Op (Patch.Rep Λ × G.V Λ)}
  {v : Vacuum ((Layout.data d).pair G)} {H₀ : Op (Bits Λ)}
variable {X₀ : Op (space G Λ)} {Y₀ : Op (Patch.Rep Λ)}

def embed (h : Range (reg G) (Λ := Λ) Ω s) (j : S ⊆ Λ) :
    Op (Patch.Rep S) →⋆ₐ[ℂ] Op (space G Λ) := atData h j

lemma embedded (h : Range (reg G) (Λ := Λ) Ω s) (j : S ⊆ Λ) (Y : Op (Patch.Rep S)) :
    Placed (reg G) (counted G Λ) (hood_sub : hood Λ S s ⊆ Λ) (embed h j Y) :=
  atData_local h j Y

lemma applied (h : Range (reg G) (Λ := Λ) Ω s) (v : Vacuum (reg G))
    (H : Op (Bits Λ)) (j : S ⊆ Λ) (X : Op (space G Λ)) (Y : Op (Patch.Rep S))
    (A B : Op (Bits S)) :
    after (observe v h H) X (embed h j) (Y * Parent.difference A B) =
      vary H (produced v h) (on_unit h) (X * embed h j Y)
        (localOp j A * halfGibbs H - halfGibbs H * localOp j B) := by
  rw [after_apply,map_mul (embed h j),←Matrix.mul_assoc,←residual]
  have e : embed h j (Parent.difference A B) = lifted h (Parent.difference
      (localOp j A) (localOp j B)) := by
    rw [←difference_map]
    rfl
  rw [e]
  rfl

end Gibbs.Probe
