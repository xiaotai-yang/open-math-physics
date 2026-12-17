import Magnets.Ward.Pair

/-! # The sign of a crossed pair of first derivatives -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {M δ u K : ℝ} {F G H J : Source ι} {m : Test ι}


def RealTest (m : Test ι) := ∀ A, m Aᴴ = conj (m A)

lemma real_budget (z : ℂ) : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
lemma real_debt (z : ℂ) : -‖z‖ ≤ z.re :=
  neg_le.mp (by rw [← Complex.neg_re];exact (real_budget _).trans_eq (norm_neg _))

lemma Controlled.bound (p : Controlled m u δ) (h : 0 ≤ u) (q : ‖A‖ ≤ K) :
    ‖m A‖ ≤ u*K := (p.1 A).trans (mul_le_mul_of_nonneg_left q h)

lemma Controlled.upper (p : Controlled m u δ) (h : 0 ≤ u) (q : ‖A‖ ≤ K) :
    (m A).re ≤ u*K := (real_budget _).trans (p.bound h q)

lemma Controlled.lower (p : Controlled m u δ) (h : 0 ≤ u) (q : ‖A‖ ≤ K) :
    -(u*K) ≤ (m A).re := (neg_le_neg (p.bound h q)).trans (real_debt _)

lemma debt (p : Controlled m u δ) (h : 0 ≤ δ) (q : ‖A‖ ≤ M) :
    -(δ*M^2) ≤ (m (A ◇ₘ Aᴴ)).re :=
  (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) q 2) h)).trans
    (p.2 A)

omit [DecidableEq ι] in
lemma cross_flip (p : RealTest m) (A B : Op ι) :
    (m (Bᴴ ◇ₘ Aᴴ)).re = (m (A ◇ₘ B)).re := by
  rw [swap,← joint_star,p];rfl

lemma turn_budget (a : ‖A‖ ≤ M) (b : ‖B‖ ≤ M) : ‖A ◃ₘ B‖ ≤ M^2 :=
  (norm_turn _ _).trans ((mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)).trans_eq
    (sq _).symm)

lemma joint_budget (a : ‖A‖ ≤ M) (b : ‖B‖ ≤ M) : ‖A ◇ₘ B‖ ≤ M^2 :=
  (norm_joint _ _).trans ((mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)).trans_eq
    (sq _).symm)

theorem cross (p : Controlled m u δ) (r : RealTest m) (i : 0 ≤ u) (j : 0 ≤ δ)
    (a : ‖A‖ ≤ M^2) (b : ‖B‖ ≤ M^2) (small : ‖A+Bᴴ‖ ≤ K) :
    (m (A ◇ₘ B)).re ≤ u*K^2 + δ*M^4 := by
  have x := p.upper i (joint_budget small (show ‖(A+Bᴴ)ᴴ‖ ≤ K by
    rw [l2_opNorm_conjTranspose]; exact small))
  simp only [conjTranspose_add,conjTranspose_conjTranspose,joint_addL,joint_addR,map_add,
    Complex.add_re,cross_flip r A B] at x
  have y := debt p j a
  have v := debt p j (show ‖Bᴴ‖ ≤ M^2 by rw [l2_opNorm_conjTranspose];exact b)
  rw [conjTranspose_conjTranspose] at v
  linarith only [x,y,v,show 0 ≤ u*K^2 by positivity]

lemma nested_budget (a : ‖A‖ ≤ M) (b : ‖B‖ ≤ M) (c : ‖C‖ ≤ M) :
    ‖A ◃ₘ B ◃ₘ C‖ ≤ M^3 :=
  (norm_turn _ _).trans ((mul_le_mul a (turn_budget b c) (norm_nonneg _)
    ((norm_nonneg _).trans a)).trans_eq (by ring))

lemma IBP.short (p : IBP m δ F) (t : Controlled m u δ) (j : 0 ≤ u) (i : 0 ≤ δ)
    (a : ‖A‖ ≤ M^3) (b : ‖F.1 ◃ₘ A‖ ≤ K) :
    ‖m (F.2 ◇ₘ A)‖ ≤ δ*M^3 + u*K :=
  (norm_le_norm_sub_add _ (m (F.1 ◃ₘ A))).trans (add_le_add
    ((p _).trans (mul_le_mul_of_nonneg_left a i)) (t.bound j b))

end Magnets.Ward
