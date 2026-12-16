import Gibbs.FinitePatch.Tolerance

/-! # An exact finite expansion and the uniformity needed for iteration -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}
variable {B : Bins r ε} {a u z : ℝ}
variable {E : Aug H G} {η : ℝ}


structure Gives (B : Bins r ε) (H : Sample d) (G : Layout d)
    (w : Vacuum (plus G)) (W : Op (Block H × G.V H.sites))
    (x : Site d) (s p : ℕ) (b a : ℝ) (Z : Aug H G)
    (L : H.sites → Axis → ℝ → Aug H G) : Prop where
  small : Tiny (double G) x p a Z
  vacuum : Z * start w (reference H).mat = 0
  localCoeff : ∀ y ∈ window H x s, ∀ j u, Tiny (double G) x p b (L y j u)
  action : ∀ Y : Op (Block H), test w W x * start w Y =
    (Z + ∑ y ∈ window H x s, ∑ j : Axis, ∑ u ∈ B.points,
      L y j u * mainRow B H G y j u) * start w Y

def Works (F : Family d) (B : Bins r ε) (C c : ℝ) (p s : ℕ) (b a : ℝ) :=
  ∀ {H : Sample d}, H ∈ F →
    (∀ y : H.sites, ∀ j u, Tiny (base d) y.val p b (atSeed (last B u) H y j)) ∧
    ∀ {G : Layout d} {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)}
      {T : State (G.V H.sites)}, Direct.Frame w W (reference H) T C c →
      ∀ x ∈ H.sites, ∃ Z L, Gives B H G w W x s p b a Z L

lemma gives (h : JumpPatch.Splits w H W x s p t (a/2) E)
    (f : Fine F p C (tol d s p t) B) (i : H ∈ F) (q : 0 ≤ t) (v : 0 < a) :
    Gives B H G w W x s p (quota s p C t a) a
      (correction B E t x s) (coeff E t) :=
  ⟨Moment.mono (correction_bound h f i q (tol_pos _ _ _ q).le) (enough _ _ _ q v),
    no_error B h,fun _ g j u => Moment.mono (coeff_bound h f i q g j u)
      (quota_bound _ _ f.pos _ _),sum_eq B h⟩

end Gibbs.FinitePatch
