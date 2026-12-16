import Gibbs.Flux.Integrate
import Gibbs.Grow.Theorem

/-! # One local profile bounds the jump and its gradient error -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Weighted
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

lemma bill {R : Op (μ × κ)} (m : Op μ) (D : Op μ) (N : Op κ)
    (z : matHsNorm (Shift.act R Y) ≤ b*t)
    (e : matHsNorm (Flux.error m D N Y R) ≤ c*b*t) :
    charge m D N Y R ≤ (3+c^2) * b^2 * t^2 := by
  rw [Flux.charge,Flux.transport]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (matHsNorm_nonneg _) z 2) (by norm_num : (0:ℝ) ≤ 3))
    (pow_le_pow_left₀ (matHsNorm_nonneg _) e 2)).trans_eq
  ring

lemma estimate [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (k : H ∈ F) (r : RealForm g)
    (j : Tiny (Layout.data d) i.val (order d p q) a A) (u : A*(reference H).mat = 0) :
    charge (field H f) (Y*Yᴴ+X) (Yᴴ*Y+N) Y (tensorOp f g A) ≤
      (3+S.price^2) * a^2 * scaleAt (S.profile t₀ h f g) (q+p+q) x ε i.val ^ 2 := by
  apply bill _ _ _ _ (l.physical k r j u)
  have f₀ := l.response (Moment.lower j (Skew.enough d p q)) u
  exact f₀.trans (mul_le_mul_of_nonneg_left
    ((l.shape.there x i.val ε).trans (mul_le_mul_of_nonneg_right (Skew.upgrade _ _ q p)
      (add_nonneg (l.shape.nn _) (sqrt_nonneg ε)))) (Moment.nonneg j))

end Gibbs.Weighted
