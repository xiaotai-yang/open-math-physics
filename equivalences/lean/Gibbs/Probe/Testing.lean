import Gibbs.Probe.Pullback

/-! # The support charge supplies the two endpoint hypotheses for every local row -/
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

abbrev good (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s)
    (H : Op (Bits Λ)) (δ K : ℝ) :=
  LocalTest.Estimate (D := reg G) (Λ := Λ) (counted G Λ) (observe v h H) δ K

lemma checks {Ω : Op (Patch.Rep M.sites × G.V M.sites)}
    (h : Range (reg G) (Λ := M.sites) Ω (n^4))
    (g : good v h (Cross.perturbed M V₀) δ K)
    (b : 0 ≤ δ) (q : δ * vol d (n^4) ≤ 1)
    (j : S ⊆ M.sites) (e : δ*(hood M.sites S (n^4)).card ≤ 1/2)
    {X : Op (space G M.sites)} {i : I ⊆ M.sites}
    (p : Placed (reg G) (counted G M.sites) i X) :
    Cross.Tests j V₀ n (after (observe v h (Cross.perturbed M V₀)) X (embed h j))
      (2*(K * LocalTest.cost δ I * ‖X‖)) := by
  have k := g.1
  have z := LocalTest.cost_pos δ I
  refine ⟨by positivity,?_⟩
  intro Y
  refine ⟨_,?_,applied h v _ j X Y⟩
  have r := endpoints h g b q (LocalTest.join p (embedded h j Y))
  exact ends_more r (cost_pair b e k I X (embed_norm (embed h j) Y))

end Gibbs.Probe
