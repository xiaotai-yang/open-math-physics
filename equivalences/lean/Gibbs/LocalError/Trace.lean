import Gibbs.LocalError.Budget
import Gibbs.LocalError.Row

/-! # An estimate for either logarithmic correction -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalError
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {Y Z : Matrix μ κ ℂ} {M : Op μ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
open FilteredList Envelope
variable {X L : Op μ} {J' N : Op κ} {m : Op μ}

def Controls (B : Binning.Bins r δ) (T : ℝ) (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (C : ℝ) (b : Site d → ℝ) : Prop :=
  ∀ i : ↥H.sites × Index B,
    Gradient.Control H.energy f g Y (list B T H i) (C*b i.1.val)

lemma transfer (v : Controls B T H f g Y C b₀) (i : ↥H.sites × Index B) :
    Gradient.Control H.energy f g Y (FilteredList.flip H.energy (list B T H i)) (C*b₀ i.1.val) := by
  rcases i with ⟨z,j,l,o⟩
  change Gradient.Control _ _ _ _ (FilteredList.right B T H (z,j,l,o))ᴴ _
  rw [FilteredList.reverse]
  exact v (z,j,!l,o)

lemma Controls.adjoint (v : Controls B T H f g Y C b₀) :
    Controls B T H g f Yᴴ C b₀ := fun i => (transfer v i).flip

lemma Controls.mass (v : Controls B T H f g Y C b₀)
    (s : Shape q b₀) (w : step d ≤ p+p) (k : 0 ≤ C)
    (h : Result B T H x (q+p) f g Y L X) :
    Envelope.mass X ≤ 4*(cap B d T * (C*b₀ x)^2) + 2*Envelope.mass L := by
  refine h.trace.trans (add_le_add (mul_le_mul_of_nonneg_left
    (weighted s w k (fun _ => matHsNorm_nonneg _) ?_ T x) (by norm_num)) le_rfl)
  intro i
  exact initial (v i)

end Gibbs.LocalError
