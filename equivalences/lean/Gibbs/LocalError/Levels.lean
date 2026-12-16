import Gibbs.LocalError.Gradient

/-! # One pair of levels for all test directions -/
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

structure Levels (B : Binning.Bins r δ) (T : ℝ) (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (x : Site d) (q p : ℕ) (C K ε : ℝ)
    (b : Site d → ℝ) (X : Op μ) (N : Op κ) : Prop where
  cost_nn : 0 ≤ C
  cutoff : 0 ≤ T
  order : step d ≤ p+p
  shape : Shape q b
  response : Reads H f g Y q b
  positive : (Y*Yᴴ).PosDef
  row : Result B T H x (q+p) f g Y 0 X
  col : Result B T H x (q+p) g f Yᴴ (noise κ ε) N
  left : (Y*Yᴴ+X).PosDef
  right : (Yᴴ*Y+N).PosDef
  regular : Trim.Four (Y*Yᴴ+X) (Yᴴ*Y+N) H f g x (q+p)
    (2*FilteredList.amplitude B d T) K
  tests : Controls B T H f g Y C b

lemma Levels.first [Nonempty κ] (z : Levels B T H f g Y x q p C K ε b₀ X N)
    (e : Gradient.Compatible H.energy f m) (i : ↥H.sites × Index B) :
    matHsNorm (loss H f g m X N Y (list B T H i)) ≤
      cost B d T C * scaleAt b₀ q x ε i.1.val :=
  z.tests.gradient z.shape z.order z.cost_nn z.cutoff e z.positive z.row z.col z.right i

lemma Levels.value (z : Levels B T H f g Y x q p C K ε b₀ X N)
    (i : ↥H.sites × Index B) :
    matHsNorm (Gradient.test H.energy f g (list B T H i) Y) ≤
      C * scaleAt b₀ q x ε i.1.val :=
  (initial (z.tests i)).trans (mul_le_mul_of_nonneg_left (z.shape.there _ _ _) z.cost_nn)

end Gibbs.LocalError
