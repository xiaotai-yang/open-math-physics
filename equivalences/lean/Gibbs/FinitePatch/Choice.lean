import Gibbs.FinitePatch.Packet

/-! # Choose all frequency cells before seeing the sample or the volume -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}


structure Fine (F : Family d) (p : ℕ) (C δ : ℝ) (B : Bins r ε) : Prop where
  pos : 0 < C
  clean : ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (a : Axis),
    Tiny (Layout.data d) x.val p δ (atSeed (rest B) H x a)
  start : ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (a : Axis) (u : ℝ),
    Tiny (Layout.data d) x.val p C (atSeed (first u) H x a)
  finish : ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (a : Axis) (u : ℝ),
    Tiny (Layout.data d) x.val p C (atSeed (last B u) H x a)

theorem choose (h : Regular F) (p : ℕ) (v : 0 < δ) :
    ∃ (r ε C : ℝ) (B : Bins r ε), Fine F p C δ B := by
  obtain ⟨R,J,j⟩ := h
  obtain ⟨K,l,g⟩ := movement d R j.nonneg
  let r := width d R J
  have q : 0 < r := width_pos _ _ j.nonneg
  have y := radiusRate_pos d R J
  obtain ⟨C,c,k⟩ := Moment.bounded d p (2*R)
    (mul_nonneg (mul_nonneg zero_le_two Parent.multiplier_pos.le) l.le)
    y (mul_nonneg zero_le_two (front_pos r).le)
  obtain ⟨η,z,e⟩ := Moment.small d p (2*R)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (bulkCost_nonneg r)) l.le) y v
  let M := ∫ u, envelopeR r u
  have n : 0 ≤ M := integral_nonneg (envelopeR_nonneg _)
  let ε := η/(M+1)
  have b : 0 < ε := by unfold ε;positivity
  obtain ⟨B⟩ := Binning.select q b
  refine ⟨r,ε,C,B,c,?_,?_,?_⟩
  · intro H i x a
    apply e (locate g l j i (stable_rest B) x a)
    have h : ε * M ≤ η := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one : M ≤ M+1) b.le).trans_eq
        (div_mul_cancel₀ η (by positivity))
    exact (norm_rest j i x a B).trans h
  · exact fun i x a u => k (locate g l j i (stable_first u _) x a) (norm_first j i x a u)
  exact fun i x a u => k (locate g l j i (stable_last B u) x a) (norm_last j i x a B u)

end Gibbs.FinitePatch
