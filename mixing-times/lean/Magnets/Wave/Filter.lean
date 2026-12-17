import Magnets.Wave.Pass

/-! # Polynomially many powers of the cutoff parameter suffice at fixed temperature -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable {n j : ℕ}

def clip (D : Energy μ) (s a : ℝ) : ℕ → Op μ → Op μ
  | 0, A => A
  | n+1, A => pass D s a (clip D s a n A)

lemma clip_sub (D : Energy μ) (s a : ℝ) (n : ℕ) (A B : Op μ) :
    clip D s a n (A-B) = clip D s a n A - clip D s a n B := by
  induction n with
  | zero => rfl
  | succ n ih => rw [clip,clip,clip,ih,pass_sub]

lemma clip_contract (p : 0 ≤ a) (D : Energy μ) (s : ℝ)
    (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (n : ℕ) :
    size D s T (clip D s a n A) ≤ size D s T A := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (pass_contract p _ _ _ _).trans ih

lemma clip_error (p : 0 ≤ a) (D : Energy μ) (s : ℝ)
    (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (n : ℕ) :
    size D s T (A-clip D s a n A) ≤ n * (a * sides D s T A) := by
  induction n with
  | zero =>
    rw [clip,sub_self,Nat.cast_zero,zero_mul]
    apply size_bound le_rfl
    intro t
    rw [Energy.rotate,map_zero,map_zero,← flat_norm,show flat (0:Op μ) = 0 from rfl,norm_zero]
  | succ n ih =>
    have h : A-clip D s a (n+1) A = A-pass D s a A + pass D s a (A-clip D s a n A) := by
      rw [clip,pass_sub];abel
    rw [h,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    exact (size_add _ _ _ _ _).trans (add_le_add (pass_error p _ _ _ _)
      ((pass_contract p _ _ _ _).trans ih))

lemma clip_shift (p : 0 < a) (b : a ≤ 1) (h : t = s ∨ t = -s)
    (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (y : j ≤ n) :
    size D s T (D.slide (j*t) (clip D s a n A)) ≤ a⁻¹^n * size D s T A := by
  induction n generalizing j with
  | zero =>
    have z : j = 0 := by omega
    simp [z,clip,Energy.slide]
  | succ n ih =>
    have w := one_le_inv₀ p |>.mpr b
    cases j with
    | zero =>
      rw [Nat.cast_zero,zero_mul,Energy.slide,neg_zero,Energy.power_zero,one_mul,mul_one]
      exact (clip_contract p.le _ _ _ _ _).trans
        (le_mul_of_one_le_left (size_pos _ _ _ _) (one_le_pow₀ w))
    | succ j =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,← slide_add,clip,← pass_slide,pow_succ',
        mul_assoc]
      exact (pass_shift p h _ _ _).trans (mul_le_mul_of_nonneg_left
        (ih (by omega)) (by positivity))

lemma clip_fixed (p : 0 ≤ a) (e : ∀ t, D.slide t A = A) (s : ℝ) (n : ℕ) :
    clip D s a n A = ((((1+a:ℝ):ℂ)⁻¹)^2)^n • A := by
  induction n with
  | zero => simp [clip]
  | succ n ih => rw [clip,ih,pass_fixed p e,pow_succ' _ n]

lemma clip_point (p : 0 < a) (b : a ≤ 1) (D : Energy μ) (s : ℝ)
    (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (n : ℕ) :
    matHsNorm (T (clip D s a (n+1) A)) ≤ 2 * a⁻¹^(n+1) * size D s T A := by
  have z (t : ℝ) (h : t = s ∨ t = -s) := clip_shift p b h D T A
    (show 1 ≤ n+1 by omega)
  simp only [Nat.cast_one,one_mul] at z
  rw [mul_assoc,two_mul]
  exact (evaluation D s T _).trans (add_le_add (z _ (Or.inl rfl)) (z _ (Or.inr rfl)))

lemma clip_mirror (p : 0 < a) (b : a ≤ 1) (j : 1 ≤ n) (e : (n:ℝ)*s = 1/2)
    (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    matHsNorm (T (D.slide (1/2) (clip D s a (n+1) A))) ≤
      2 * a⁻¹^(n+1) * size D s T A := by
  have k (i : ℕ) (h : i ≤ n+1) := clip_shift p b (Or.inl rfl : s = s ∨ s = -s) D T A h
  apply (evaluation D s T _).trans
  rw [slide_add,slide_add,← e,show s+n*s=((n+1:ℕ):ℝ)*s by push_cast;ring,
    show -s+n*s=((n-1:ℕ):ℝ)*s by rw [Nat.cast_sub j,Nat.cast_one];ring,
    mul_assoc,two_mul]
  exact add_le_add (k _ le_rfl) (k _ (by omega))

end Magnets.Wave
