import Gibbs.ApplyWeight.Coefficient

/-! # Move a single rapidly decaying coefficient past the logarithmic weight -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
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
  {D W : Op (μ × κ)}

lemma product (p : X.PosDef) (q : N.PosSemidef) (V E : Op (μ × κ))
    (Y : Matrix μ κ ℂ) (h : FirstOrder.charge (root X N) V ≤ a)
    (e : Flux.squareAt X N Y E ≤ b^2) (l : 0 ≤ b) :
    matHsNorm (root X N * ((V*E)*vec Y)) ≤ a*b := by
  have y : matHsNorm (E*vec Y) ≤ matHsNorm (root X N * (E*vec Y)) := by
    rw [←Shift.vec_act,FirstOrder.vec_norm,Flux.transport]
    exact expands p q _
  have t := le_of_sq_le_sq ((norm E Y X N).trans_le e) l
  rw [Matrix.mul_assoc V]
  apply (move _ V _ y).trans
  exact mul_le_mul h t (matHsNorm_nonneg _)
    (le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) h)

lemma simplify (x y : Site d) (p q : ℕ) (a b c : ℝ) :
    c*(a*w (q+p) x y)*(width x y^q*b) = c*a*(w p x y*b) := by
  have j := (Weight.pos x y).ne'
  rw [w,pow_add,w]
  field_simp

def factor (S : Setup F p q) := cost S * S.b

lemma factor_pos (S : Setup F p q) : 0 < factor S := mul_pos (cost_pos _) S.coeff

end Gibbs.ApplyWeight
