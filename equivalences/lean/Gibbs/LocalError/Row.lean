import Gibbs.LocalError.Amplitude

/-! # Control both residuals by the same function of the center -/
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

open FilteredList MovingList

lemma Reads.moved (v : Reads H f g Y q b₀) (h : RealForm g)
    (l : MovingList.Localized F B T q C) (u : H ∈ F) (i : ↥H.sites × Index B) :
    Gradient.Control H.energy f g Y (list B T H i) (C*b₀ i.1.val) := by
  intro s p t
  have y := v (l u i p t) (neutral B T H i s t)
  rw [shiftedRow,apply_test f h] at y
  exact y.trans_eq (mul_right_comm _ _ _)

lemma Reads.both (v : Reads H f g Y q b₀) (h : RealForm g)
    (l : MovingList.Localized F B T q C) (u : H ∈ F) (i : ↥H.sites × Index B) :
    Gradient.Control H.energy f g Y (list B T H i) (C*b₀ i.1.val) ∧
    Gradient.Control H.energy f g Y (FilteredList.flip H.energy (list B T H i)) (C*b₀ i.1.val) := by
  refine ⟨v.moved h l u i,?_⟩
  rcases i with ⟨z,a,b,o⟩
  change Gradient.Control _ _ _ _ (FilteredList.right B T H (z,a,b,o))ᴴ _
  rw [FilteredList.reverse]
  exact v.moved h l u (z,a,!b,o)

lemma initial {D : Energy ι} {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op κ}
    {A : Op ι} (h : Gradient.Control D f g Y A a) :
    matHsNorm (Gradient.test D f g A Y) ≤ a := by
  simpa only [Regularization.move,Trim.origin,Energy.slide,neg_zero,Energy.power_zero,
    one_mul,mul_one,abs_zero,exp_zero,mul_zero] using h 0 (by norm_num) 0


end Gibbs.LocalError
