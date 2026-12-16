import Gibbs.Shell.Local

/-! # Differences of nested approximations form a finite expansion -/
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

def factor (D a : ℝ) := D*(1+exp a)

lemma factor_pos (l : 0 < D) (a : ℝ) : 0 < factor D a := by unfold factor; positivity

def inc (U : ℕ → Op μ) : ℕ → Op μ
  | 0 => U 0
  | n+1 => U (n+1)-U n

omit [Fintype μ] [DecidableEq μ] in
lemma compressed (U : ℕ → Op μ) (N : ℕ) :
    ∑ n ∈ range (N+1), inc U n = U N := by
  induction N with
  | zero => simp [inc]
  | succ n k => rw [sum_range_succ,k,inc,add_sub_cancel]

lemma cost_inc (j : 0 < a) (l : 0 < D) (e : ‖A‖ ≤ D) (P : ℕ → Op μ)
    (k : ∀ n : ℕ, ‖P n-A‖ ≤ D * exp (-a*n)) (n : ℕ) :
    ‖inc P n‖ ≤ factor D a * exp (-a*n) := by
  cases n with
  | zero =>
    have f := k 0
    simp only [Nat.cast_zero,mul_zero,exp_zero,mul_one] at f
    have g := mul_le_mul_of_nonneg_left (Real.one_le_exp j.le) l.le
    simp only [inc,Nat.cast_zero,mul_zero,exp_zero,mul_one,factor]
    linarith only [norm_le_norm_sub_add (P 0) A,e,f,g]
  | succ n =>
    have f := k n
    rw [norm_sub_rev] at f
    apply (norm_sub_le_norm_sub_add_norm_sub (P (n+1)) A (P n)).trans
    apply (add_le_add (k _) f).trans
    rw [factor,mul_add,mul_one,add_mul,mul_assoc D (exp a),←exp_add,
      Nat.cast_succ,show a + -a*((n:ℝ)+1) = -a*n by ring]

end Gibbs.Shell
