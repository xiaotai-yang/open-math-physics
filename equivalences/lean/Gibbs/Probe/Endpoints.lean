import Gibbs.Probe.Physical

/-! # Both sides of a local insertion obey the same support bound -/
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

lemma lifted_price (h : Range (reg G) (Λ := Λ) Ω s)
    (g : LocalTest.Estimate (D := reg G) (Λ := Λ) (counted G Λ) (observe v h H₀) δ K)
    (b : 0 ≤ δ) (q : δ * vol d s ≤ 1) (p : Placed (reg G) (counted G Λ) i X₀)
    (l : Local (Layout.data d) j Y₀) (u : ‖Y₀‖ ≤ a) :
    ‖observe v h H₀ (X₀ * lifted h Y₀)‖ ≤
      K * LocalTest.cost δ I * ‖X₀‖ * exp (size Λ S s) * a := by
  have z := LocalTest.cost_pos δ I
  have k := g.1
  exact (extra g b q p (lifted_local h l)).trans
    (mul_le_mul_of_nonneg_left ((lifted_bound h _).trans u) (by positivity))

lemma endpoints (h : Range (reg G) (Λ := Λ) Ω (n^4))
    (g : LocalTest.Estimate (D := reg G) (Λ := Λ) (counted G Λ) (observe v h H₀) δ K)
    (b : 0 ≤ δ) (q : δ * vol d (n^4) ≤ 1) (p : Placed (reg G) (counted G Λ) i X₀) :
    Ends (vary H₀ (produced v h) (on_unit h) X₀) H₀ n
      (K * LocalTest.cost δ I * ‖X₀‖) := by
  have z := LocalTest.cost_pos δ I
  have k := g.1
  refine ⟨by positivity,?_⟩
  intro S j A a
  obtain ⟨l,r⟩ := physical j a
  rw [←right,←left]
  exact ⟨lifted_price h g b q p r ((embed_norm _ _).trans (Parent.transpose_le A)),
    lifted_price h g b q p l (embed_norm _ _)⟩

end Gibbs.Probe
