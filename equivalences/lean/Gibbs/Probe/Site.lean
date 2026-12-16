import Gibbs.Probe.Energy

/-! # The local estimate eliminates a site in a complex Gibbs test -/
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
variable {W₁ : Op (Patch.Rep M.sites × G.V M.sites)}
  {τ : State (G.V M.sites)} {C c₀ α D₀ D₁ : ℝ}

theorem eliminate (p : Cross.Window M V₀ T S Z R n r J L ε)
    (y : Cross.Window M (mirror V₀) T S Z R n r J L ε)
    (h : Range (reg G) (Λ := M.sites) U₁ (n^4))
    (g : good v h (Cross.perturbed M V₀) δ K)
    (b : 0 ≤ δ) (q : δ * vol d (n^4) ≤ 1)
    (_j : z ∈ M.sites) (e : δ*Z.card ≤ 1/2)
    (a : hood M.sites S (n^4) ⊆ Z) (u : hood M.sites {z} (4*n^4) ⊆ Z)
    (c₁ : hood M.sites B₀ (r+R+R) ⊆ T)
    (t : 0 < γ) (l : 2 * price M.sites Z B₀ R n r J L ε ≤ γ * (δ/64))
    (k : ∀ P : Op (Patch.Rep S), Projection P →
      ‖P*Parent.region (M.piece p.localSet) B₀*P‖ ≤ γ →
      ‖counted G M.sites (miss v M.sites {z}) * (embed h p.localSet P * gate v h z)‖ ≤ δ/64) :
    ∃ Q, LocalTest.Removal v (counted G M.sites) (observe v h (Cross.perturbed M V₀))
      δ K z Z Q := by
  have m := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_card a)) b).trans e
  have v₁ := local_energy p y h g b q m c₁
  have r₀ : 0 ≤ price M.sites Z B₀ R n r J L ε := mul_nonneg zero_le_two (p.price_nonneg _)
  exact LocalTest.from_energy (j := p.outer) v₁ t b g.1 r₀ l e
    (fun Y => (embedded h p.localSet Y).up a _) (gate_proj v h z)
    ((gate_local v h z).up u _) (gate_idle v h z p.localSet)
    (insert_gate v h _ z) (Parent.region_psd _ _).isHermitian k

end Gibbs.Probe
