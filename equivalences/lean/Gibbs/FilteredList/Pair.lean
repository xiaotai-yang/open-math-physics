import Gibbs.FilteredList.Budget

/-! # Construct both logarithmic levels for the physical filtered list -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

def amplitude (B : Bins r δ) (d : ℕ) (T : ℝ) := scale d (Index B) (bound T)

def weights (B : Bins r δ) (T : ℝ) (H : Sample d) (x : Site d) (q : ℕ) :
    ↥H.sites × Index B → ℝ := coeff x q (amplitude B d T)

lemma amplitude_pos (B : Bins r δ) (d : ℕ) (T : ℝ) : 0 < amplitude B d T := scale_pos _ _ _

def Result (B : Bins r δ) (T : ℝ) (H : Sample d) (x : Site d) (q : ℕ)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ)
    (U V : Op μ) :=
  Adjust (f ∘ list B T H) (g ∘ right B T H) (weights B T H x q) Y U V

theorem pair [Nonempty κ] (B : Bins r δ) (h : 0 ≤ T) (H : Sample d) (x : Site d)
    (v : Weight.step d ≤ q+q) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (p : 0 < ε) (u : (Y*Yᴴ).PosDef) :
    ∃ G Z, Result B T H x q f g Y 0 G ∧ Result B T H x q g f Yᴴ (noise κ ε) Z ∧
      (Y*Yᴴ+G).PosDef ∧ (Yᴴ*Y+Z).PosDef ∧
      Trim.Shield (Y*Yᴴ+G) (Yᴴ*Y+Z) f g (Trim.test H T) x q (amplitude B d T) :=
  Envelope.prepare f g (fun i => (coeff_pos (amplitude_pos B d T) x q i).le)
    (load_le _ (list_le B h H) x v) (load_le _ (right_le B h H) x v)
    (cover B H x q _ T) (amplitude_pos B d T)
    (fun _ _ => cut_star _ (onsite_hermitian _ _) _) p u

end Gibbs.FilteredList
