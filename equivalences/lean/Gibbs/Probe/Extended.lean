import Gibbs.Probe.Cost

/-! # A local multiplier may be absorbed into the unnormalized test -/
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

lemma extra {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {F : Op μ →L[ℂ] ℂ} {Y : Region d}
    (g : LocalTest.Estimate f F δ K) (h : 0 ≤ δ) (q : δ * vol d s ≤ 1)
    (p : Placed D f i A) (w : Placed D f (hood_sub : hood Λ Y s ⊆ Λ) B) :
    ‖F (A*B)‖ ≤ K * LocalTest.cost δ I * ‖A‖ * exp (size Λ Y s) * ‖B‖ := by
  refine (g.2 _ _ _ (LocalTest.join p w)).trans ?_
  have m := g.1
  have e := LocalTest.cost_pos δ I
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (cost_more h q Λ I Y) m)
    (norm_mul_le A B) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Gibbs.Probe
