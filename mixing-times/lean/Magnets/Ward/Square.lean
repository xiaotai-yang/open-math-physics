import Magnets.Ward.Cross

/-!
# A positive square of many scores

Using a sum rather than a normalized mean keeps the diagonal count explicit.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {M δ u K : ℝ} {F G H J : Source ι} {m : Test ι}


variable {D : Op ι} {α β γ R t : ℝ} {k : ℕ}

omit [DecidableEq ι] in
lemma square_re (A B : Op ι) (m : Test ι) (t : ℝ) (q : Bᴴ = B) (p : RealTest m) :
    let C := A + (t*Complex.I) • B
    (m (C ◇ₘ Cᴴ)).re = (m (A ◇ₘ Aᴴ)).re + 2*t*(m (A ◇ₘ B)).im +
      t^2*(m (B ◇ₘ B)).re := by
  have e : m (B ◇ₘ Aᴴ) = conj (m (A ◇ₘ B)) := by
    rw [←p,joint_star,q,swap]
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,map_mul,
    Complex.conj_ofReal,Complex.conj_I,q,joint_addR,joint_addL,joint_smulR,
    joint_smulL,map_add,map_smul,smul_eq_mul,e,Complex.add_im,Complex.add_re,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

omit [DecidableEq ι] in
lemma block_sum (Z : ℕ → Op ι)
    (g : ∀ i < k, ∀ j < k, (m (Z i ◇ₘ (Z j)ᴴ)).re ≤ α + if i = j then β else 0) :
    (m ((∑ i ∈ range k, Z i) ◇ₘ (∑ i ∈ range k, Z i)ᴴ)).re ≤
      (k:ℝ)^2*α + k*β := by
  simp only [conjTranspose_sum,joint_sumL,joint_sumR,map_sum,Complex.re_sum]
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ => (k:ℝ)*α+β) ?_).trans_eq ?_
  · intro i h
    refine (sum_le_sum fun j e => g i (mem_range.mp h) j (mem_range.mp e)).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq,if_pos h]
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
lemma linear_sum (Z : ℕ → Op ι)
    (g : ∀ i < k, (m (Z i ◇ₘ B)).im ≤ γ) :
    (m ((∑ i ∈ range k, Z i) ◇ₘ B)).im ≤ k*γ := by
  simp only [joint_sumL,map_sum,Complex.im_sum]
  exact (sum_le_sum fun i h => g i (mem_range.mp h)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

lemma sum_budget (Z : ℕ → Op ι) (a : ∀ i < k, ‖Z i‖ ≤ 2*M^3) (b : ‖B‖ ≤ M)
    (p : 1 ≤ M) :
    ‖(∑ i ∈ range k, Z i) + ((k:ℂ)*Complex.I) • B‖ ≤ k*(3*M^3) := by
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum fun i h => a i (mem_range.mp h))) le_rfl).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,norm_smul,norm_mul,Complex.norm_I,
    Complex.norm_natCast,mul_one]
  linarith only [mul_le_mul_of_nonneg_left (b.trans
    (le_self_pow₀ p (by decide : (3:ℕ) ≠ 0))) (Nat.cast_nonneg (α:=ℝ) k)]

lemma square (Z : ℕ → Op ι) (p : Controlled m u δ) (i : 0 ≤ δ) (o : RealTest m)
    (v : 0 < k) (j : 1 ≤ M) (w : Bᴴ = B) (b : ‖B‖ ≤ M) (a : ∀ i < k, ‖Z i‖ ≤ 2*M^3)
    (g : ∀ i < k, ∀ j < k, (m (Z i ◇ₘ (Z j)ᴴ)).re ≤ α + if i = j then β else 0)
    (h : ∀ i < k, (m (Z i ◇ₘ B)).im ≤ γ) :
    -(α + 2*γ + β/(k:ℝ) + 9*δ*M^6) ≤ (m (B ◇ₘ B)).re := by
  have t := debt p i (sum_budget Z a b j)
  have l := square_re (∑ i ∈ range k, Z i) B m k w o
  simp only [Complex.ofReal_natCast] at l
  rw [l] at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^2)
  have y := linear_sum Z h
  have z : (k:ℝ)^2*(β/k) = k*β := by field_simp
  linarith only [t,z,block_sum Z g,mul_le_mul_of_nonneg_left y
    (show 0 ≤ (k:ℝ) by positivity)]

end Magnets.Ward
