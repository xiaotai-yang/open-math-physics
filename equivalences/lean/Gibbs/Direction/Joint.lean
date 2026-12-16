import Gibbs.Direction.Row

/-! # Every joint annihilator acts through the same list -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Direction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight Expansion

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {M : ListCoeff H G} {Z : Joint H G} {A : Op (Block H)} {i : H.sites}


def price (d p q : ℕ) (u b z : ℝ) :=
  3*(Nearest.factor (p+need d p q)*u)*b*Weight.budget d*z

lemma price_pos (d p q : ℕ) (u₀ : 0 < a) (b₀ : 0 < b) (z₀ : 0 < z) :
    0 < price d p q a b z := by
  unfold price
  have := budget_pos d
  have := Nearest.factor_pos (p+need d p q)
  positivity

variable {u : ℝ}

lemma estimate {j : Axis} {v : ℝ} (f : Ready w W T C c) (k : Contract.Good d p C c z)
    (g : Control (plus G) H.sites p q b (M j v)) (i : H.sites) :
    ∀ y : H.sites, Tiny (plus G) i.val p (b*z*Weight.w q i.val y.val)
      (after H G W M i y j v) := by
  intro y
  rw [mul_right_comm]
  exact k (spreads f.unit f.quasi f.coeff) (g i y)

lemma joint (f : Ready w W T C c) (l : Expansion.Gives B w W T p q b M) (v : 0 < b)
    (m : Contract.Good d (p+need d p q) C c u) (k : Contract.Good d p C c z)
    (g : Tiny (plus G) i.val (p+need d p q) a Z) (h : Z * ((reference H).mat ⊗ₖ T.mat) = 0) :
    ∃ N : Coeff H G,
      (∀ (y : H.sites) j r, Tiny (plus G) i.val p
        (a*price d p q u b z*Weight.w q i.val y.val) (N y j r)) ∧
      ∀ Y : Op (Block H), Z * (Y ⊗ₖ T.mat) = operator B H G N * (Y ⊗ₖ T.mat) := by
  have g' := m (pulls f.unit f.quasi f.coeff) g
  obtain ⟨U,r,e⟩ := row f g' h
  refine ⟨after H G W (combine H G U M) i,?_,?_⟩
  · intro y j r₀
    have t := Feedback.product r (l.coeff j r₀)
      (mul_nonneg (Nearest.factor_pos _).le (Moment.nonneg g')) v.le
    have t' := estimate (M:=combine H G U M) (j:=j) (v:=r₀) f k t i y
    refine Moment.mono t' (le_of_eq ?_)
    unfold price
    ring
  intro Y
  rw [←send f]
  exact recovery f _ _ (glue l U e Y)

end Gibbs.Direction
