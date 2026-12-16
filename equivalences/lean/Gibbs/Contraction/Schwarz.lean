import Gibbs.Contraction.Adjoint

/-! # Schwarz inequality for the pullback of a recovered test -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
namespace Channel
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}
variable (P : Channel j f) {B : Op μ}

lemma pull_hermitian (b : B.IsHermitian) : (P.pull B).IsHermitian := by
  rw [Matrix.IsHermitian,pull,← compress_star]
  simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,b.eq,Matrix.mul_assoc]

lemma pull_unit : P.pull 1 = 1 := by
  simpa using P.pull_kept 1

lemma pull_add (X Y : Op μ) : P.pull (X+Y) = P.pull X + P.pull Y := by
  simp only [pull,Matrix.mul_add,Matrix.add_mul,compress_add]
  abel

lemma pull_sub (X Y : Op μ) : P.pull (X-Y) = P.pull X - P.pull Y := by
  simp only [pull,Matrix.mul_sub,Matrix.sub_mul,compress_add,compress_sub]
  abel

lemma pull_bound (b : B.IsHermitian) : ‖P.pull B‖ ≤ ‖B‖ := by
  apply norm_of_hermitian_tests (P.pull_hermitian b) (norm_nonneg _)
  intro σ
  rw [← P.send_mean]
  exact (P.send σ).mean_bound _

def variance (f : Op κ →⋆ₐ[ℂ] Op μ) (X : Op μ) (A : Op κ) (W : Op μ) :=
  let Q := W*X - f A*W
  compress f (Q * Qᴴ)

lemma variance_pos (f : Op κ →⋆ₐ[ℂ] Op μ) (X : Op μ) (A : Op κ) (W : Op μ) :
    (variance f X A W).PosSemidef :=
  compress_pos f (CkgGap.posSemidef_mul_conjTranspose_self _)

lemma variance_eq {A : Op κ} (b : B.IsHermitian) (a : A.IsHermitian) (U : Op μ) :
    variance f B A U =
      compress f (U*(B*B)*Uᴴ) - compress f (U*B*Uᴴ) * A -
      (A * compress f (U*B*Uᴴ) - A * compress f (U*Uᴴ) * A) := by
  unfold variance
  dsimp only
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,b.eq,← embed_star,a.eq,
    ← compress_left,← compress_left,← compress_right,← compress_right,← compress_sub,
    ← compress_sub,← compress_sub, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

theorem schwarz (b : B.IsHermitian) :
    (P.pull (B*B) - P.pull B * P.pull B).PosSemidef := by
  have q := (variance_pos f B (P.pull B) P.W).add (variance_pos f B (P.pull B) P.V)
  rw [variance_eq b (P.pull_hermitian b), variance_eq b (P.pull_hermitian b)] at q
  have w := P.pull_unit
  simp only [pull,mul_one,compress_add] at w
  have k : P.pull B * (compress f (P.W*P.Wᴴ) + compress f (P.V*P.Vᴴ)) * P.pull B =
      P.pull B * P.pull B := by rw [w,mul_one]
  rw [Matrix.mul_add,Matrix.add_mul] at k
  simp only [pull,compress_add,Matrix.mul_add,Matrix.add_mul] at q k ⊢
  convert q using 1
  apply sub_eq_zero.mp
  apply Eq.trans _ (sub_eq_zero.mpr k.symm)
  abel

end Channel
end Gibbs.Recovery
