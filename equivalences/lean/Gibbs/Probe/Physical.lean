import Gibbs.Probe.Conclusion
import Gibbs.Probe.Extended

/-! # Two actions of a physical observable on the doubled lattice -/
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

lemma physical (j : S ⊆ Λ) {A : Op (Bits Λ)} (p : Supported S A) :
    Local (Layout.data d) j (leftOp _ _ A) ∧
    Local (Layout.data d) j (rightOp _ _ Aᵀ) := by
  obtain ⟨Y,rfl⟩ := Central.support p j
  constructor
  · refine ⟨leftOp (Bits S) (Bits S) Y,?_⟩
    change sites j _ = _
    rw [sites,Alignment.both,left_test,tensor_test,map_one,left_test]
  · refine ⟨rightOp (Bits S) (Bits S) Yᵀ,?_⟩
    change sites j _ = _
    rw [sites,Alignment.both,right_test,tensor_test,map_one,RealForm.localOp,right_test]

def lifted (h : Range (reg G) (Λ := Λ) Ω s) (Y : Op (Patch.Rep Λ)) : Op (space G Λ) :=
  pull (on_unit h) (leftOp _ _ Y)

lemma lifted_bound (h : Range (reg G) (Λ := Λ) Ω s) (Y : Op (Patch.Rep Λ)) :
    ‖lifted h Y‖ ≤ ‖Y‖ := (pull_norm _ _).le.trans (embed_norm _ _)

lemma lifted_local (h : Range (reg G) (Λ := Λ) Ω s) (l : Local (Layout.data d) j Y₀) :
    Placed (reg G) (counted G Λ) (hood_sub : hood Λ S s ⊆ Λ) (lifted h Y₀) := by
  rw [lifted,pull_apply]
  exact (Triple.main (G := G) l).pull h.pull

end Gibbs.Probe
