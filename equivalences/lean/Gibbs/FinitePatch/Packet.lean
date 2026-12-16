import Gibbs.FinitePatch.Bounds

/-! # Each averaged letter inherits the same localization constants -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}


lemma average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (B : Bins r ε) (u : ℝ) (l : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ v in B.cell u, f v‖ ≤ C :=
  (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (volume_finite B u))
    (fun v _ => h v)).trans (mul_le_of_le_one_right l (volume_le B u))

lemma stable_last (B : Bins r ε) (u : ℝ) :
    Stable (last B u) r (2 * Parent.multiplier) := by
  intro μ κ _ _ _ _ D P G Q f b h
  let L := (both f).toLinearMap.toContinuousLinearMap
  change ‖L (∫ v in B.cell u, Binning.row D P v) - ∫ v in B.cell u, Binning.row G Q v‖ ≤ _
  have i := (row_int D P).integrableOn (s:=B.cell u)
  rw [←L.integral_comp_comm i,←integral_sub (L.integrable_comp i) (row_int G Q).integrableOn]
  exact average B u (mul_nonneg (mul_nonneg zero_le_two Parent.multiplier_pos.le)
    h.nonneg) (row_diff h)

lemma norm_last (j : Bounds F R J) (i : H ∈ F) (x : H.sites) (a : Axis)
    (B : Bins r ε) (u : ℝ) :
    ‖atSeed (last B u) H x a‖ ≤ 2*front (width d R J) :=
  average (f:=Binning.row H.energy (onsite H.sites (x,a))) B u
    (mul_nonneg zero_le_two (front_pos _).le) (norm_first j i x a)

end Gibbs.FinitePatch
