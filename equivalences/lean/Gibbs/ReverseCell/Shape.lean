import Gibbs.ReverseCell.Bound

/-! # One squared amplitude at the source and one at the center -/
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

lemma remote_nn (S : Setup F p q) : 0 ≤ remoteFee S :=
  mul_nonneg (factor_nn (size_pos S).le p q) (sq_nonneg _)

lemma local_nn (S : Setup F p q) : 0 ≤ localFee S := mul_nonneg (sq_nonneg _) (cost_nn _)

lemma source_nn (a : Start.Covers S.bins H f g Y R) (l : (Y*Yᴴ).PosDef)
    (b : Site d → ℝ) (i : H.sites) :
    0 ≤ source S H f g Y R b i :=
  add_nonneg (add_nonneg (site_nn a l i) (Envelope.nonneg (a.positive i)))
    (mul_nonneg (remote_nn S) (sq_nonneg _))

lemma center_nn (S : Setup F p q) (b : Site d → ℝ) (x : Site d) (e : 0 ≤ ε) :
    0 ≤ center S b x ε :=
  mul_nonneg (local_nn S) (add_nonneg (sq_nonneg _) e)

lemma combine (m : 0 ≤ a) (z : 0 ≤ b) (w : 1 ≤ t) (u : 0 ≤ s)
    (e : 2*s ≤ a+t*c+K+b) (l : 0 ≤ K) :
    s ≤ t * ((a+b+c)+K) := by
  linarith only [u,e,mul_le_mul_of_nonneg_right w (add_nonneg (add_nonneg m z) l)]

theorem bound [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (v : RealForm g) (e : 0 ≤ ε) (s : 1 ≤ q)
    (a : Start.Covers S.bins H f g Y R) (j : H.sites × Axis) (u : ↥S.bins.points) :
    Flux.squareAt (Y*Yᴴ+X) (Yᴴ*Y+N) Y (Start.cell S.bins H f g j u.val) ≤
      (width x j.1.val^q)^2 * (source S H f g Y R (S.profile t₀ h f g) j.1 +
        center S (S.profile t₀ h f g) x ε) :=
  combine (site_nn a l.positive _) (Envelope.nonneg (a.positive j.1))
    (one_le_pow₀ (one_le_pow₀ (le_trans (by norm_num) (Weight.three _ _))))
    (sq_nonneg _) (reduced l v e s a j u) (center_nn _ _ _ e)

end Gibbs.ReverseCell
