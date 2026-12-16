import Gibbs.FirstOrder.Scale

/-! # Sum the complete expansion without counting sites -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}

def volume (B : Binning.Bins r δ) (d : ℕ) :=
  Fintype.card Axis * ((B.points.card:ℝ) * Weight.budget d)

lemma volume_nn (B : Binning.Bins r δ) (d : ℕ) : 0 ≤ volume B d := by
  have := budget_pos d
  unfold volume
  positivity

lemma sum_cost (B : Binning.Bins r δ) (H : Sample d) (z : Site d) (h : 0 ≤ c) :
    ∑ y : H.sites, ∑ _ : Axis, ∑ _u ∈ B.points, c*w (step d) z y.val ≤
    volume B d * c := by
  simp only [sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Weight.row H.sites z) h) (by positivity)) (by positivity)).trans_eq
  unfold volume
  ring

abbrev Table (H : Sample d) (ν : Type) := H.sites → Axis → ℝ → Op ν

def assemble (B : Binning.Bins r δ) (V E : Table H ν) :=
  ∑ y : H.sites, ∑ j : Axis, ∑ r ∈ B.points, V y j r * E y j r

lemma total {V E : Table H ν} (x z : Site d) (p q : ℕ)
    (h : ∀ y j r, charge D (V y j r) ≤ a*width x z^p*w (q+step d) z y.val)
    (l : ∀ y j r, r ∈ B.points → error D P Q (E y j r) ≤ b*width x y.val^q)
    (k : 0 ≤ a) (m : 0 ≤ b) :
    matHsNorm (dev D P Q (assemble B V E)) ≤ volume B d * (a*b*width x z^(p+q)) := by
  apply (sum_le _ _ _ _ _).trans
  apply le_trans _ (sum_cost B H z (mul_nonneg (mul_nonneg k m) (pow_pos (Weight.pos _ _) _).le))
  refine sum_le_sum fun y _ => (sum_le _ _ _ _ _).trans (sum_le_sum fun j _ =>
    (sum_le _ _ _ _ _).trans (sum_le_sum fun r g => ?_))
  exact local_term x y.val z p q (h y j r) (l y j r g) k m

end Gibbs.FirstOrder
