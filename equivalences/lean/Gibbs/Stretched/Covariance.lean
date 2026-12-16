import Gibbs.Stretched.Equivalence
import Gibbs.Static.Clustering

/-! # Stretched-exponential covariance decay under weak local perturbations -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Scale
open Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

variable {C c m : ℝ}

def StretchedClusters (F : Family d) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ H ∈ F, ∀ (X Y : Region d) (x : X ⊆ H.sites) (y : Y ⊆ H.sites),
    X.Nonempty → Y.Nonempty → ∀ r : ℕ, Apart r X Y →
    ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
      ‖covariance H.target (localOp x A) (localOp y B)‖ ≤
        C * sqrt (X ∪ Y).card * exp (-c*(r:ℝ)^power d) * ‖A‖ * ‖B‖

lemma quarter_power (d : ℕ) (v : 0 < c) (h : 4 ≤ r) :
    exp (-c * ((r/4 : ℕ):ℝ)^power d) ≤ exp (-(c/(8:ℝ)^power d)*(r:ℝ)^power d) := by
  have g : (r:ℝ) ≤ 8*((r/4 : ℕ):ℝ) := by exact_mod_cast (show r ≤ 8*(r/4) by omega)
  have e := rpow_le_rpow (by positivity) g (power_pos d).le
  rw [mul_rpow (by positivity) (by positivity)] at e
  rw [neg_mul,neg_mul,exp_le_exp,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ c/(8:ℝ)^power d)).trans
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma short_range (hx : X.Nonempty) (v : 0 < c)
    (l : 2 * exp (c*(s:ℝ)^power d) ≤ m) (g : r ≤ s) :
    2 ≤ m * sqrt (X ∪ Y).card * exp (-c*(r:ℝ)^power d) := by
  have u : 1 ≤ sqrt ((X ∪ Y).card:ℝ) :=
    one_le_sqrt.mpr (Nat.one_le_cast.mpr (hx.inl (t := Y)).card_pos)
  have b : 1 ≤ exp (c*(s:ℝ)^power d) * exp (-c*(r:ℝ)^power d) := by
    rw [← exp_add,one_le_exp_iff,neg_mul,← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr g) (power_pos d).le) v.le)
  have j : 0 < m := lt_of_lt_of_le (by positivity) l
  calc
    _ ≤ 2 * exp (c*(s:ℝ)^power d) * 1 * exp (-c*(r:ℝ)^power d) := by linarith
    _ ≤ _ := by gcongr

theorem Stretched.clusters (b : Stretched F) (h : Regular F) : StretchedClusters F := by
  obtain ⟨R,J,p⟩ := h
  obtain ⟨C,c,hC,hc,k⟩ := b
  let a := c/(8:ℝ)^power d
  let L := 4*(R+1)
  let D := max (3*C) (2 * exp (a*(L:ℝ)^power d))
  have j : 0 < a := by unfold a; positivity
  have l : 0 < D := by unfold D; positivity
  refine ⟨D,a,l,j,?_⟩
  intro S hs X Y x y hx _ r t A B
  by_cases hr : L ≤ r
  · have z := k S hs _ (union_subset x y) hx.inl (r/4)
    have u := covariance_of_joint x y (p.range S hs) t (by unfold L at hr; omega) z
      (by positivity) A B
    apply u.trans
    have e := quarter_power d hc (show 4 ≤ r by unfold L at hr; omega)
    have f : 3*C ≤ D := le_max_left _ _
    rw [mul_left_comm (sqrt _) C,← mul_assoc C,← mul_assoc 3,← mul_assoc 3]
    gcongr
  · apply (covariance_bound _ _ _).trans
    have z := short_range (Y := Y) (m := D) hx j (le_max_right _ _) (le_of_not_ge hr)
    exact mul_le_mul (mul_le_mul z (localOp_norm x A) (norm_nonneg _) (by positivity))
      (localOp_norm y B) (norm_nonneg _) (by positivity)

theorem Qualitative.robust_stretched (q : Qualitative F) (h : Regular F) (R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ StretchedClusters (perturb F R δ) := by
  obtain ⟨δ,p,b⟩ := q.stable_stretched h R
  exact ⟨δ,p,b.clusters (h.perturb p.le)⟩

end Gibbs
