import Gibbs.Bicolor.Evaluation
import Gibbs.Bicolor.Scaling

/-! # The covariance estimate for a perturbed sample -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

lemma pref_ge (R L : ℕ) : 2 ≤ pref R L :=
  le_mul_of_one_le_right zero_le_two (Real.one_le_exp
    (mul_nonneg (rate_pos R L).le (Nat.cast_nonneg _)))

def marks (p : ℝ) (d k : ℕ) (g : ℝ) :=
  p*((price d k g)⁻¹*(price d k g)⁻¹)

lemma marks_pos (n : 0 < p) (d k : ℕ) (g : ℝ) : 0 < marks p d k g := by
  unfold marks price
  positivity

lemma two_point (a : Base Λ D k g) (n : 0 < p) (h : coded Z (total Λ D) p)
    (e : Expansion Λ D W k (marks p d k g) F) (v : HermitianOn Λ W)
    (T : Energy (Bits Λ)) (b : T.mat = total Λ D + total Λ W)
    (s : Strong Z k R L) (l : k+k ≤ R) (r : R ≤ L) (P : Scale d R L) (z : p ≤ P.q)
    (x : X ⊆ Λ) (y : Y ⊆ Λ) (j : X.Nonempty) {m : ℕ} (o : Apart m X Y)
    (f : Supported X H) (t : Supported Y J) :
    ‖covariance T.gibbs H J‖ ≤ pref R L * X.card * Real.exp (-spanRate R L * m) * ‖H‖ * ‖J‖ := by
  rcases le_total m R with u|u
  · exact (covariance_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (close u j L) (norm_nonneg _)) (norm_nonneg _))
  apply extend T.gibbs f t
  intro A B i k' f' t'
  obtain ⟨w,i₀,t₀⟩ := discount a e v (R := R) (by omega)
  have y₀ := w.bound i₀ s l r n x y u o i k' f' t' P le_rfl
    (by simpa using z : p*(1*1) ≤ P.q) t₀ T.gibbs.mean
    (masked_means a n h e v T b)
  exact y₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pref_ge R L) (Nat.cast_nonneg _)) (Real.exp_pos _).le)


end Gibbs.Bicolor
