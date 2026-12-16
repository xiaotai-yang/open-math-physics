import Gibbs.Probe.Testing
import Gibbs.Probe.Adjoint

/-! # The adjoint Hamiltonian controls the opposite side of the test -/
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

lemma reflect_norm (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s)
    (H : Op (Bits Λ)) (X : Op (space G Λ)) :
    ‖observe v h Hᴴ Xᴴ‖ = ‖observe v h H X‖ := by
  have y : star (observe v h H X) = observe v h Hᴴ Xᴴ :=
    reflect H (produced v h) (on_unit h) X
  rw [←y,norm_star]

lemma flip (h : Range (reg G) (Λ := Λ) Ω s) (g : good v h H₀ δ K) :
    good v h H₀ᴴ δ K := by
  refine ⟨g.1,?_⟩
  intro I i A p
  have y := reflect_norm v h H₀ Aᴴ
  rw [conjTranspose_conjTranspose] at y
  have t := g.2 _ _ _ (adj p)
  rw [l2_opNorm_conjTranspose] at t
  exact y.le.trans t

lemma reverse (h : Range (reg G) (Λ := Λ) Ω s) (v : Vacuum (reg G))
    (H : Op (Bits Λ)) (X Y : Op (space G Λ)) (k : Y.IsHermitian) :
    ‖observe v h H (Y*X)‖ = ‖observe v h Hᴴ (Xᴴ*Y)‖ := by
  rw [←reflect_norm v h H,conjTranspose_mul,k.eq]

end Gibbs.Probe
