import Gibbs.Reach.Area

/-! # A single family of constants for all doubled generators and all frequencies -/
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

structure Estimates (F : Family d) (p : ℕ) (r a : ℝ) : Prop where
  rate : 0 < r
  coef : 0 < a
  jump : ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (j : Axis) (u : ℝ),
      Tiny (Layout.data d) x.val p (a*envelope r u) (atSeed (first u) H x j)
  loss : ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (j : Axis),
      Tiny (Layout.data d) x.val p a (atSeed drift H x j)

theorem uniform (h : Regular F) (p : ℕ) : ∃ r a, Estimates F p r a := by
  obtain ⟨R,J,j⟩ := h
  obtain ⟨C,z,m⟩ := rows j p
  obtain ⟨K,l,w⟩ := drifts j p
  refine ⟨width d R J,C+K,width_pos _ _ j.nonneg,add_pos z l,?_,?_⟩
  · exact fun i x a u => Moment.mono (m i x a u)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right l.le) (pos _ _).le)
  exact fun i x a => Moment.mono (w i x a) (le_add_of_nonneg_left z.le)


end Gibbs.Reach
