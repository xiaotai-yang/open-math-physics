import Gibbs.Bicolor.Discount
import Gibbs.Static.Covariance
import Gibbs.Spectral.Clustering

/-! # Homogeneity and the short-distance estimate -/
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

lemma unitize (a : Supported X H) :
    ∃ P, Supported X P ∧ ‖P‖ ≤ 1 ∧ (‖H‖ : ℂ) • P = H := by
  by_cases h : H = 0
  · exact ⟨H,a,by rw [h,norm_zero];exact zero_le_one,by rw [h,smul_zero]⟩
  refine ⟨(‖H‖ : ℂ)⁻¹ • H,fun x i => ⟨(a x i).1.smul_left _,(a x i).2.smul_left _⟩,
    (norm_smul_inv_norm (𝕜 := ℂ) h).le,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr h)) _⟩

lemma homogeneous (ρ : State (Bits Λ)) (H J : Op (Bits Λ)) (u v : ℂ) :
    covariance ρ (u • H) (v • J) = (u*v) * covariance ρ H J := by
  rw [covariance,covariance,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    State.mean_smul,State.mean_smul,State.mean_smul,mul_sub,
    mul_mul_mul_comm u v (ρ.mean H)]

lemma extend (ρ : State (Bits Λ)) (u : Supported X H) (v : Supported Y J)
    (b : ∀ A B, Supported X A → Supported Y B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ‖covariance ρ A B‖ ≤ c) :
    ‖covariance ρ H J‖ ≤ c * ‖H‖ * ‖J‖ := by
  obtain ⟨A,i,f,x⟩ := unitize u
  obtain ⟨B,j,t,y⟩ := unitize v
  rw [← x,← y,homogeneous,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg H),Real.norm_of_nonneg (norm_nonneg J),
    x,y,mul_assoc c,mul_comm c]
  exact mul_le_mul_of_nonneg_left (b A B i j f t) (by positivity)

def pref (R L : ℕ) := 2 * Real.exp (spanRate R L * R)

lemma close {m : ℕ} (o : m ≤ R) (x : X.Nonempty) (L : ℕ) :
    2 ≤ pref R L * X.card * Real.exp (-spanRate R L * m) := by
  have z := rate_pos R L
  have e := Real.one_le_exp (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr o) z.le))
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add] at e
  have j : (1:ℝ) ≤ X.card := Nat.one_le_cast.mpr x.card_pos
  rw [pref,mul_right_comm _ (X.card:ℝ),mul_assoc 2]
  exact (le_mul_of_one_le_right zero_le_two e).trans (le_mul_of_one_le_right (by positivity) j)


end Gibbs.Bicolor


