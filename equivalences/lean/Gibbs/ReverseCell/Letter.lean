import Gibbs.ReverseCell.Trace

/-! # Dominate the actual residual of each filtered letter -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ReverseCell
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}
open FilteredList
variable {I : ↥H.sites × Index S.bins}

def size (S : Setup F p q) := amplitude S.bins d S.cutoff

lemma size_pos (S : Setup F p q) : 0 < size S := amplitude_pos _ _ _

def slack (S : Setup F p q) (x y : Site d) :=
  ((1+size S)*width x y^(q+p))^2

lemma slack_one (S : Setup F p q) (x y : Site d) : 1 ≤ slack S x y := by
  have t : 1 ≤ width x y := le_trans (by norm_num) (Weight.three x y)
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right
    (size_pos S).le) (one_le_pow₀ t))

abbrev residual (S : Setup F p q) (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (I : ↥H.sites × Index S.bins) :=
  Gradient.test H.energy f g (list S.bins S.cutoff H I) Y

lemma letter (l : S.Valid t₀ h f g x ε X N) (I : ↥H.sites × Index S.bins) :
    residual S H f g Y I * (residual S H f g Y I)ᴴ ≤
      ((slack S x I.1.val):ℂ) • (Y*Yᴴ+X) := by
  have a := size_pos S
  have w := Weight.pos x I.1.val
  have n : ∀ j : ↥H.sites × Index S.bins, 0 ≤ coeff x (q+p) (size S) j :=
    fun j => (coeff_pos a _ _ j).le
  have u := l.row.letter n (coeff_eq x (q+p) (size S) I) (by positivity)
  refine u.trans (Envelope.increase ?_ l.left.posSemidef.nonneg)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) 2

end Gibbs.ReverseCell
