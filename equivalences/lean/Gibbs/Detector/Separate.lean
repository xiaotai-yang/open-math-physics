import Gibbs.Detector.Cutoff

/-! # An unusually large response produces a local distinguishing test -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

lemma gap_values {x y z w e : ℝ} (b : 0 ≤ y) (a : 0 ≤ e) (p : 8*(y+e) < x)
    (t : z ≤ y+e) (k : w ≤ x/4+e) : (x/4)⁻¹ * z ≤ 1/2 ∧ w ≤ x/2 := by
  have j : 0 < x := by linarith
  rw [inv_mul_le_iff₀ (show 0 < x/4 by positivity)]
  constructor <;> linarith

lemma mul_error (j : Projection P) (u : ‖B - A‖ ≤ ε) (v : ‖P*B‖ ≤ a) :
    ‖P*A‖ ≤ a+ε := by
  have m : ‖P*A - P*B‖ ≤ ε := by
    rw [←Matrix.mul_sub]
    exact (norm_mul_le P (A-B)).trans ((mul_le_of_le_one_left (norm_nonneg (A-B)) j.bound).trans
      ((norm_sub_rev A B).le.trans u))
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (P*B)).trans (add_le_add m v)

lemma split_test (f : Op ι →⋆ₐ[ℂ] Op μ) {D : Op ι} (h : D.IsHermitian)
    (e : ‖f D - A‖ ≤ ε) (q : Select ρ A τ) (k : 8*(amp σ A + ε) < amp ρ A) :
    ∃ Q : Op ι, Projection Q ∧ wt σ (f Q) ≤ 1/4 ∧ 3/4 ≤ wt τ (f Q) := by
  have y := (norm_nonneg _).trans e
  have w := nn σ A
  have p : 0 < amp ρ A := lt_of_le_of_lt (mul_nonneg (by norm_num) (add_nonneg w y)) k
  obtain ⟨P,u,v,o⟩ := cutoff f h (div_pos p (show (0:ℝ) < 4 by norm_num))
  have j := u.embed f
  have a := (triangle σ (f D) A).trans (add_le_add le_rfl e)
  have g := gap_values w y k a (mul_error j e v)
  refine ⟨1-P,u.other,?_,?_⟩
  · rw [map_sub,map_one]
    exact rare j.other ((o σ).trans g.1)
  rw [map_sub,map_one]
  exact q.small p j g.2

end Gibbs.Detector
