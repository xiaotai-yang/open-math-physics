import Gibbs.LocalError.One

/-! # The complete row estimate at a corrected level -/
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

def weight (m X : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) :=
  Gradient.level m (Y*Yᴴ+X) (Yᴴ*Y+N)

def loss (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (m X : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (A : Op H.Space) :=
  Gradient.test H.energy f g A (Gradient.grad m Y) -
      Shift.act (weight m X N Y) (Gradient.test H.energy f g A Y)

theorem Controls.gradient [Nonempty κ] (v : Controls B T H f g Y C b₀)
    (s : Shape q b₀) (w : step d ≤ p+p) (k : 0 ≤ C) (l : 0 ≤ T)
    (e : Gradient.Compatible H.energy f m) (a : (Y*Yᴴ).PosDef)
    (u : Result B T H x (q+p) f g Y 0 X)
    (z : Result B T H x (q+p) g f Yᴴ (noise κ ε) N)
    (n : (Yᴴ*Y+N).PosDef) (i : ↥H.sites × Index B) :
    matHsNorm (loss H f g m X N Y (list B T H i)) ≤
      cost B d T C * scaleAt b₀ q x ε i.1.val := by
  have j := v.adjoint.sqrt_mass s w k z (noise_trace ε).le
  have h := v.sqrt_mass s w k u
    (show Envelope.mass (0:Op μ) ≤ ε from by
      rw [←noise_trace (κ := κ) ε]
      simpa [Envelope.mass] using Envelope.nonneg z.base)
  apply (Gradient.corrected e a (mul_nonneg k (s.nn _)) (v i) (transfer v i)
    (u.base.trans u.lower) (z.base.trans z.lower) n).trans
  rw [cost,add_mul _ _ (scaleAt _ _ _ _ _),mul_assoc (Multiplier.constant/2),mul_assoc (2*FilteredList.bound T)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (s.there _ _ _) k) (half_pos Multiplier.constant_pos).le) ?_
  apply mul_le_mul (sizes B l f g i) _ (by positivity)
    (mul_nonneg zero_le_two (bound_pos l).le)
  rw [mul_assoc,two_mul]
  exact (add_le_add h j).trans (add_le_add
    (mul_le_mul_of_nonneg_left (s.here _ _ _) (toll_pos B d T k).le)
    (mul_le_mul_of_nonneg_left (s.here _ _ _) (toll_pos B d T k).le))

end Gibbs.LocalError
