import Gibbs.Averaging.Orbit

/-! # Iterated resolvents -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Averaging
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {L : Generator μ}
  {a b c x y δ ε T r : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def step (h : H.IsHermitian) (T : ℝ) (A : Op μ) := Classical.choose (solve h T A)

def run (h : H.IsHermitian) (T : ℝ) (A : Op μ) (n : ℕ) := (step h T)^[n] A

@[simp] lemma start (h : H.IsHermitian) (T : ℝ) (A : Op μ) : run h T A 0 = A := rfl

lemma equation (h : H.IsHermitian) (T : ℝ) (A : Op μ) (n : ℕ) :
    run h T A (n+1) - ham T H (run h T A (n+1)) = run h T A n := by
  rw [run,Function.iterate_succ_apply']
  exact Classical.choose_spec (solve h T _)

lemma bounded (h : H.IsHermitian) (T : ℝ) (A : Op μ) (n : ℕ) :
    ‖run h T A n‖ ≤ ‖A‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n k => exact (resolvent_bound h (equation h T A n)).trans k

lemma selfadjoint (h : H.IsHermitian) (T : ℝ) (v : A.IsHermitian) (n : ℕ) :
    (run h T A n).IsHermitian := by
  induction n with
  | zero => exact v
  | succ n k => exact hermitian h (equation h T A n) k

lemma Slow.applied {F : Generator μ} (h : H.IsHermitian)
    (g : Slow (ham T H) F A x) (n : ℕ) : ‖F (run h T A n)‖ ≤ 2^n*x := by
  suffices Slow (ham T H) F (run h T A n) (2^n*x) from this.now
  induction n with
  | zero => simpa only [pow_zero,one_mul,start] using g
  | succ n k =>
    rw [pow_succ',mul_assoc]
    exact k.next h (equation h T A n)

end Gibbs.Averaging
