import Gibbs.Probe.Lattice

/-! # Detecting the partition function on the full lattice -/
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

lemma conclude (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s)
    (p : 0 < δ) (l : δ ≤ 1)
    (q : LocalTest.Cleans v (counted G Λ) (observe v h H₀) δ) :
    partition H₀ ≠ 0 := by
  intro y
  let A := leftOp (Bits Λ) (Bits Λ) (NormedSpace.exp H₀)
  have m := Triple.main (G := G) (LocalTest.full (Layout.data d) (Λ := Λ) A)
  have t := LocalTest.detection q p l (empty v h y) (m.pull h.pull)
  apply detected H₀ (produced v h) (on_unit h)
  rw [pull_apply]
  exact t

end Gibbs.Probe
