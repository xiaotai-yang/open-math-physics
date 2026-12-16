import Gibbs.FinitePatch.Residual

/-! # The mesh precision can be fixed after the patch size and filter parameter -/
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


def tol (d s p : ℕ) (t : ℝ) := (3*(t+1)*loss d s p)⁻¹

lemma tol_pos (d s p : ℕ) (q : 0 ≤ t) : 0 < tol d s p t := by
  have g := loss_pos d s p
  unfold tol
  positivity

lemma enough (d s p : ℕ) (q : 0 ≤ t) (v : 0 < a) :
    a/2 + t*(3*(a/2)*(tol d s p t * loss d s p)) ≤ a := by
  have z := loss_pos d s p
  have y := tol_pos d s p q
  apply (add_le_add (le_refl (a/2)) (mul_le_mul_of_nonneg_right
    (show t ≤ t+1 from le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ 3*(a/2)*(tol d s p t * loss d s p)))).trans_eq
  rw [show (t+1)*(3*(a/2)*(tol d s p t * loss d s p)) =
    a/2 * ((3*(t+1)*loss d s p)*tol d s p t) by ring,tol,
    mul_inv_cancel₀ (by positivity),mul_one,add_halves]

def quota (s p : ℕ) (C t a : ℝ) := C+t*(3*(a/2)*(C*drift s p))

lemma le_quota (s p : ℕ) (y : 0 < C) (q : 0 ≤ t) (v : 0 < a) :
    C ≤ quota s p C t a := by
  have w := drift_pos s p
  exact le_add_of_nonneg_right (by positivity)

lemma quota_bound (s p : ℕ) (y : 0 < C) (t a : ℝ) :
    t*(3*(a/2)*(C*drift s p)) ≤ quota s p C t a :=
  le_add_of_nonneg_left y.le

end Gibbs.FinitePatch
