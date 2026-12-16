import Gibbs.Weighted.Majorant

/-! # Uniform error envelope for the true CKG jumps at their own center -/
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

lemma kills (H : Sample d) (P : Op H.Space) (u : ℝ) :
    Binning.row H.energy P u * (reference H).mat = 0 := by
  rw [Binning.row_map]
  exact Binning.kills _ _

lemma order_le (d p q : ℕ) : order d p q ≤ Skew.demand d p q :=
  Nat.le_add_right _ _

lemma frequency [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : Reach.Estimates F (Skew.demand d p q) r a)
    (η : 0 ≤ ε) (j : Axis) (u : ℝ) :
    Flux.charge (field H f) (Y*Yᴴ+X) (Yᴴ*Y+N) Y
      (jump H.energy (onsite H.sites (i,j)) (tensorOp f g) u) ≤
      fee p q S.price a * (S.profile t₀ h f g i.val ^ 2+ε) * Reach.envelope r u :=
  (estimate l k v (i:=i) (Moment.lower (e.jump k i j u) (order_le d p q))
    (kills H _ u)).trans (major η e.rate _ _ _ _ _ _ _)

def spent (S : Setup F p q) (a r : ℝ) := fee p q S.price a * DecaySpace.mass r

lemma integral_bound (h : 0 ≤ ε) (S : Setup F p q) (a r b : ℝ) :
    (∫ u, fee p q S.price a * (b^2+ε) * Reach.envelope r u) ≤
      spent S a r * (b^2+ε) := by
  rw [integral_const_mul,spent]
  exact (mul_le_mul_of_nonneg_left (DecaySpace.below r)
    (mul_nonneg (fee_nn _ _ _ _) (add_nonneg (sq_nonneg _) h))).trans_eq (by ring)

end Gibbs.Weighted
