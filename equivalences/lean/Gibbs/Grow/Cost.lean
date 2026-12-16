import Gibbs.Grow.Readout

/-! # Write the product failure count as a single data observable -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

def meter (M : H.sites → Op (Block H)) := ∑ i, M i

lemma additivity (ρ : State (Block H)) (M : H.sites → Op (Block H)) :
    wt ρ (meter M) = ∑ i, wt ρ (M i) := by
  simp only [wt,meter,Parent.mean_sum,Complex.re_sum]

lemma read (f : Direct.Frame w U (reference H) τ C c)
    (s : ∀ i : H.sites, Readout w U τ i.val (M i)) (ρ : State (Block H)) :
    wt ρ (meter M) = totalCost w (input U f.unit ρ τ) := by
  rw [additivity,totalCost]
  apply sum_congr rfl
  intro i _
  exact congrArg Complex.re ((Patch.Slice.mean (s i) ρ).trans
    (input_mean f.unit ρ τ _).symm)

lemma positive (f : Direct.Frame w U (reference H) τ C c)
    (s : ∀ i : H.sites, Readout w U τ i.val (M i)) (ρ : State (Block H)) :
    0 ≤ wt ρ (meter M) := by
  rw [additivity]
  exact sum_nonneg fun i _ => (Complex.nonneg_iff.mp (ρ.mean_nonneg (f.read (s i)).1)).1


end Gibbs.Grow
