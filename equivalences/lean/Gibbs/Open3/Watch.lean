import Gibbs.Open3.RegionalProbe
import Gibbs.Open3.Condition
import Gibbs.Bicolor.Covariance

/-! # Positive conditional states of the discounted columns -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

open Bath
def watch (p : ℝ) (F : Region d → Op (Bits Λ)) (M : Op (Bits Λ)) : Sensor Λ :=
  measured p (probe F M)

structure Columns (F : Region d → Op (Bits Λ)) : Prop where
  spread : Spread Λ 2 50 F
  empty : F ∅ = 1
  small : ∀ T ⊆ Λ, ‖F T‖ ≤ (1:ℝ)^T.card

lemma discounted (a : Base Λ D 2 J) (e : Expansion Λ D V 2 p F) (u : HermitianOn Λ V) :
    Columns (pay (price d 2 J)⁻¹ (columns (total Λ D) F)) := by
  obtain ⟨x,y,z⟩ := discount a e u (by decide : 2 ≤ 50)
  exact ⟨x,y,z⟩

lemma sensor (a : Masked Λ D V 2 p F) : Simple (measured p F) :=
  ⟨regular_local a,regular_pair a,measured_one _ a.empty⟩

lemma watch_positive (i : 0 ≤ p) (F : Region d → Op (Bits Λ)) (A : Region d) (s : Bits Λ) :
    Bright (watch p F 1 A s) := by
  apply measured_positive _ i
  rw [probe,Matrix.mul_one]
  exact posSemidef_conjTranspose_mul_self _

namespace Columns
variable (a : Columns F)
include a

lemma simple (p : ℝ) : Simple (watch p F 1) :=
  ⟨column_local a.spread (empty_subset _) (Supported.one _) p,
    column_simple a.spread p,measured_one p (by simp [probe,a.empty])⟩

lemma bound (i : 0 ≤ p) (j : A ⊆ Λ) (s : Bits Λ) : ‖watch p F 1 A s‖ ≤ p ^ A.card := by
  have h := a.small A j
  rw [one_pow] at h
  have q : ‖probe F 1 A‖ ≤ (1:ℝ)^A.card := by
    rw [probe,Matrix.mul_one,one_pow]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_one₀ h (norm_nonneg _) h
  simpa only [mul_one] using measured_bound s i q

lemma test (p : ℝ) (i : X ⊆ Λ) (h : Supported X M) (m : ‖M‖ ≤ 1) :
    Probe (watch p F 1) (watch p F M) X :=
  ⟨i,column_local a.spread i h p,column_pair a.spread i h p,
    fun _ _ => measured_dom p F m _⟩

end Columns
end Gibbs.Open3
