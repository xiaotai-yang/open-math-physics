import Gibbs.Shell.Tail
import Gibbs.Detector.Controls

/-! # Change the Hamiltonian before iterating the resolvent -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

lemma ham_error (t : 0 ≤ T) (A K H : Op μ) (l : ‖A‖ ≤ 2) :
    ‖ham T K A - ham T H A‖ ≤ 4*T*‖H-K‖ := by
  have k : ham T K A - ham T H A = ham T (K-H) A := by
    rw [ham_apply,ham_apply,ham_apply,Matrix.sub_mul,Matrix.mul_sub,←smul_sub]
    congr 1
    abel
  rw [k,ham_apply,norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg t,norm_sub_rev H K]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) t).trans
  have q := mul_le_mul_of_nonneg_right l (norm_nonneg (K-H))
  linarith only [mul_le_mul_of_nonneg_left q t]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {f : Op κ →⋆ₐ[ℂ] Op μ}
  {Y P : Op κ}

lemma deviation (g : K.IsHermitian) (p : P.IsHermitian)
    (l : ∀ n : ℕ, let B := run g T (f Y) n
      ‖ham T K B - ham T (f P) B‖ ≤ 2^n * ε) (n : ℕ) :
    ‖run g T (f Y) n - f (run p T Y n)‖ ≤ 2^n * (2*ε) := by
  induction n with
  | zero =>
    have o := l 0
    dsimp only at o
    rw [pow_zero,one_mul] at o
    have b := (norm_nonneg _).trans o
    rw [Averaging.start,Averaging.start,sub_self,norm_zero]
    positivity
  | succ n ih =>
    have v := Averaging.shift (equation g T (f Y) n) (embed_hermitian f p)
      (mapped (equation p T Y n) f)
    apply (v.trans (add_le_add ih (l _))).trans
    exact le_of_eq (by rw [pow_succ]; ring)

end Gibbs.Shell
