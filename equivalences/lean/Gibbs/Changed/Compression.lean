import Gibbs.Changed.Vector

/-! # Compare tested operators with no envelope for the changed system -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Changed
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Parent
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op μ →⋆ₐ[ℂ] Op κ}
  {ρ σ : State μ} {A B P : Op μ} {Q : Op κ} {D : Energy μ} {H : Energy κ}
  {a b c C L u v r T : ℝ}
  {d R s n m : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}

lemma right_integral (f : Op μ →⋆ₐ[ℂ] Op κ) (P : Op κ) {g : ℝ → Op μ} {w : ℝ → ℝ}
    (i : Integrable g) (j : Integrable w)
    (k : ∀ t, ‖f (g t) * P‖ ≤ C*w t) :
    ‖f (∫ t, g t) * P‖ ≤ C*∫ t, w t := by
  let Y : Op μ →L[ℂ] Op κ := LinearMap.toContinuousLinearMap {
    toFun := fun X => f X * P
    map_add' := fun X Z => by rw [map_add,Matrix.add_mul]
    map_smul' := fun a X => by rw [map_smul,Matrix.smul_mul,RingHom.id_apply] }
  change ‖Y (∫ t, g t)‖ ≤ _
  rw [←Y.integral_comp_comm i,←integral_const_mul]
  exact norm_integral_le_of_norm_le (j.const_mul _) (ae_of_all _ k)

lemma one_sided {x y : ℝ} (p : Projection P) (v : B*P = 0)
    (s : ‖A‖ ≤ x) (l : ‖A-B‖ ≤ y) :
    ‖Aᴴ*A*P‖ ≤ 2*y*x := by
  have w : ‖A*P‖ ≤ ‖A-B‖ := by
    have k := (norm_mul_le (A-B) P).trans
      (mul_le_of_le_one_right (norm_nonneg _) p.bound)
    rwa [Matrix.sub_mul,v,sub_zero] at k
  rw [Matrix.mul_assoc]
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose,mul_comm]
  apply (mul_le_mul (w.trans l) s (norm_nonneg _) ((norm_nonneg _).trans l)).trans
  have q := (norm_nonneg _).trans l
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left q one_le_two)
    ((norm_nonneg _).trans s)

end Gibbs.Changed
