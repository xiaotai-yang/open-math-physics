import Gibbs.Static.Covariance
import Gibbs.Propagation.MLSI
import Gibbs.Static.Stability

/-!
# The quantitative all-sizes estimate implies clustering

The new exponent is one quarter of the old one. Neither of the two separated
subsystems needs to satisfy a mixing assumption itself.
-/
noncomputable section
open Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {F : Family d} {X Y : Region d} {r R : ℕ} {C c M : ℝ}

lemma joint_volume (hx : X.Nonempty) (hy : Y.Nonempty) :
    (1 : ℝ) + (X ∪ Y).card ≤ 3 * X.card * Y.card := by
  have x : (1:ℝ) ≤ X.card := Nat.one_le_cast.mpr hx.card_pos
  have y : (1:ℝ) ≤ Y.card := Nat.one_le_cast.mpr hy.card_pos
  have u : ((X ∪ Y).card : ℝ) ≤ X.card + (Y.card:ℝ) := by exact_mod_cast card_union_le X Y
  linarith [one_le_mul_of_one_le_of_one_le x y, le_mul_of_one_le_left (by positivity) x
    (b := (Y.card:ℝ)), le_mul_of_one_le_right (by positivity) y (a := (X.card:ℝ))]

lemma joint_decay (hx : X.Nonempty) (hy : Y.Nonempty) (hC : 0 < C) (hc : 0 < c)
    (hm : 9*C*exp c ≤ M) (r : ℕ) :
    3 * (C * (1 + (X ∪ Y).card) * exp (-c * ((r/4 : ℕ):ℝ))) ≤
      M * X.card * Y.card * exp (-(c/4)*r) := by
  have hr : (r:ℝ) ≤ 4*((r/4 : ℕ):ℝ)+4 := by
    exact_mod_cast (show r ≤ 4*(r/4)+4 by omega)
  have e : exp (-c * ((r/4 : ℕ):ℝ)) ≤ exp c * exp (-(c/4)*r) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hr hc.le]
  calc
    _ ≤ 3 * (C * (3 * X.card * Y.card) * (exp c * exp (-(c/4)*r))) := by
      have v := joint_volume hx hy
      gcongr
    _ = 9*C*exp c * X.card * Y.card * exp (-(c/4)*r) := by ring
    _ ≤ _ := by gcongr

lemma close_decay (hx : X.Nonempty) (hy : Y.Nonempty) (hc : 0 < c)
    (hm : 2*exp (c*R) ≤ M) (hr : r < 4*R) :
    2 ≤ M * X.card * Y.card * exp (-(c/4)*r) := by
  have hmpos : 0 ≤ M := le_trans (by positivity) hm
  have h : (r:ℝ) < 4*(R:ℝ) := by exact_mod_cast hr
  have k : 1 ≤ exp (c*R) * exp (-(c/4)*r) := by
    rw [← exp_add]
    exact one_le_exp_iff.mpr (by linarith [mul_lt_mul_of_pos_left h hc])
  have x : (1:ℝ) ≤ X.card := Nat.one_le_cast.mpr hx.card_pos
  have y : (1:ℝ) ≤ Y.card := Nat.one_le_cast.mpr hy.card_pos
  calc
    _ ≤ 2*exp (c*R)*1*1*exp (-(c/4)*r) := by linarith
    _ ≤ _ := by gcongr

theorem AllSizes.clusters (b : AllSizes F) (h : Regular F) : Clusters F := by
  obtain ⟨R,J,p⟩ := h
  obtain ⟨C,c,hC,hc,k⟩ := b
  let M := max (9*C*exp c) (2*exp (c*R))
  refine ⟨M,c/4,by unfold M; positivity,by positivity,?_⟩
  intro S hs X Y x y hx hy r a A B
  by_cases hr : 4*R ≤ r
  · have z := k S hs _ (union_subset x y) hx.inl (r/4)
    have u := covariance_of_joint x y (p.range S hs) a (by omega) z (by positivity) A B
    exact u.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (joint_decay hx hy hC hc (le_max_left _ _) r)
        (norm_nonneg A)) (norm_nonneg B))
  · apply (covariance_bound _ _ _).trans
    have z := close_decay (M := M) hx hy hc (le_max_right _ _) (lt_of_not_ge hr)
    exact mul_le_mul (mul_le_mul z (localOp_norm x A) (norm_nonneg _) (by unfold M; positivity))
      (localOp_norm y B) (norm_nonneg _) (by unfold M; positivity)

theorem MLSI.clusters (m : MLSI F) (h : Regular F) : Clusters F :=
  (m.allSizes h).clusters h

/-- Robust clustering from the one-radius criterion. The latter is required
on the enlarged range and incident bound. -/
theorem robust_from_qualitative (h : Regular F) (q : Qualitative F)
    (one : ∀ R J, 0 ≤ J → OneRadius d R J) : Robust F := by
  intro R
  obtain ⟨δ,hδ,m⟩ := stable_from_qualitative h one q R
  have b := h.perturb (R := R) hδ.le
  exact ⟨δ,hδ,m.clusters b⟩

end Gibbs
