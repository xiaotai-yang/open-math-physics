import Gibbs.Recovery.SpinBounds
import Gibbs.Conditioning.Logarithm
import Gibbs.CKG.Positive

/-! # A column pairing bounded in the state inner product -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery
variable {e : Op ι →⋆ₐ[ℂ] Op μ} {X : Col μ α} {U : Op μ}

variable (ρ : State μ)

def pair (X Y : Col μ α) := ρ.mean (∑ i, (X i)ᴴ * Y i)

lemma pair_sum (X Y : Col μ α) : pair ρ X Y = ∑ i, ρ.mean ((X i)ᴴ * Y i) := by
  exact map_sum ρ.meanMap _ _

lemma pair_star (X Y : Col μ α) : star (pair ρ X Y) = pair ρ Y X := by
  simp only [pair, ← State.mean_star, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose]

lemma small_pair (h : SmallCol X) : (pair ρ X X).re ≤ 1 :=
  (Complex.re_le_norm _).trans ((ρ.mean_bound _).trans h)

lemma pair_re {Y : Col μ α} (h : (pair ρ X X).re ≤ 1) (k : (pair ρ Y Y).re ≤ 1) :
    (pair ρ X Y).re ≤ 1 := by
  have p : 0 ≤ pair ρ (X-Y) (X-Y) :=
    ρ.mean_nonneg (posSemidef_sum _ (fun _ _ => posSemidef_conjTranspose_mul_self _))
  have q : 0 ≤ (pair ρ (X-Y) (X-Y)).re := (Complex.nonneg_iff.mp p).1
  have a : pair ρ (X-Y) (X-Y) =
      (pair ρ X X - pair ρ Y X) - (pair ρ X Y - pair ρ Y Y) := by
    simp only [pair,Pi.sub_apply,conjTranspose_sub,Matrix.mul_sub, Matrix.sub_mul,
      Finset.sum_sub_distrib,State.mean_diff]
  rw [a, ← pair_star ρ X Y, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    Complex.star_def,Complex.conj_re] at q
  linarith

lemma align (z : ℂ) : ∃ c : ℂ, star c * c = 1 ∧ star c * z = (‖z‖:ℂ) := by
  let c := Complex.exp (z.arg * Complex.I)
  have a : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖c‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  have k : c * (‖z‖:ℂ) = z := (mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I _)
  refine ⟨c,a,?_⟩
  exact (congrArg (fun y => star c * y) k.symm).trans
    (by rw [← mul_assoc,a,one_mul])

lemma pair_bound {Y : Col μ α} (h : (pair ρ X X).re ≤ 1) (k : (pair ρ Y Y).re ≤ 1) :
    ‖pair ρ X Y‖ ≤ 1 := by
  obtain ⟨c,hc,q⟩ := align (pair ρ X Y)
  have a : pair ρ (c • X) (c • X) = pair ρ X X := by
    simp only [pair,Pi.smul_apply,conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm c (star c),hc,one_smul]
  have b : pair ρ (c • X) Y = (‖pair ρ X Y‖:ℂ) := by
    rw [← q]
    simp only [pair, Pi.smul_apply,conjTranspose_smul,Matrix.smul_mul,
      ← Finset.smul_sum, State.mean_smul]
  have n := pair_re ρ (a ▸ h : (pair ρ (c • X) (c • X)).re ≤ 1) k
  rwa [b,Complex.ofReal_re] at n

lemma SmallCol.left_mul (p : SmallCol X) (h : ‖U‖ ≤ 1) : SmallCol (left α U X) := by
  classical
  rw [small_col_iff] at p ⊢
  change ‖column (fun i => U * X i)‖ ≤ 1
  rw [← column_action]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_one₀ ((embed_norm _ _).trans h) (norm_nonneg _) p)

end Recovery
end Gibbs
