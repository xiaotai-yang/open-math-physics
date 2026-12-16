import Gibbs.Probe.Patch

/-! # The actual complex perturbation obeys a two-sided local energy estimate -/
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
variable {L : ℝ} {B₀ : Region d} {U₁ : Op (Patch.Rep M.sites × G.V M.sites)}

theorem local_energy (p : Cross.Window M V₀ T S Z R n r J L ε)
    (y : Cross.Window M (mirror V₀) T S Z R n r J L ε)
    (h : Range (reg G) (Λ := M.sites) U₁ (n^4))
    (g : good v h (Cross.perturbed M V₀) δ K)
    (b : 0 ≤ δ) (q : δ * vol d (n^4) ≤ 1)
    (e : δ*(hood M.sites S (n^4)).card ≤ 1/2)
    (c : hood M.sites B₀ (r+R+R) ⊆ T) :
    LocalTest.EnergyBound (D := reg G) (Λ := M.sites) (counted G M.sites)
      (observe v h (Cross.perturbed M V₀)) δ K (price M.sites Z B₀ R n r J L ε)
      (embed h p.localSet (Parent.region (M.piece p.localSet) B₀)) := by
  intro I i X l
  refine ⟨on_right p h g b q e c l,?_⟩
  have k := flip h g
  rw [←mirrored] at k
  have a := on_right y h k b q e c (adj l)
  rw [l2_opNorm_conjTranspose,mirrored] at a
  rw [reverse h v _ _ _ (embed_hermitian _ (Parent.region_psd _ _).isHermitian)]
  exact a

end Gibbs.Probe
