import Gibbs.Reach.Interpolate

/-! # A common integrable bound for every localized exact row -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

theorem rows (j : Bounds F R J) (p : ℕ) :
    ∃ C > 0, ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (a : Axis) (u : ℝ),
      Tiny (Layout.data d) x.val p (C*envelope (width d R J) u) (atSeed (first u) H x a) := by
  obtain ⟨K,l,g⟩ := movement d R j.nonneg
  let r := width d R J
  have w := front_pos r
  obtain ⟨C,c,k⟩ := Moment.bounded d (p+p) (2*R)
    (mul_nonneg (mul_nonneg zero_le_two Parent.multiplier_pos.le) l.le)
    (radiusRate_pos d R J) (mul_nonneg zero_le_two w.le)
  refine ⟨C + front r,by positivity,?_⟩
  intro H i x a u
  have m := k (locate g l j i (stable_first u _) x a) (norm_first j i x a u)
  apply transfer (Moment.mono m (le_add_of_nonneg_right w.le)) (pos _ _).le
  have h : Parent.Decay H.energy (onsite H.sites (x,a)) r :=
    seed_decay H.energy_mat (j.range _ i) (j.incident _ i) j.nonneg _
  have q := h.row_bound (width_pos _ _ j.nonneg) (onsite_hermitian _ _) 0 u
  exact q.trans ((square_bound r u).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left c.le) (sq_nonneg _)))


end Gibbs.Reach
