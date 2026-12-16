import Gibbs.Rows.Energy

/-! # Quadratic scaling of the exact sampler energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
namespace Expense

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}

variable {d : ℕ}

lemma modes_smul (D : Energy μ) (P Z : Op μ) (a : ℝ) (i : μ × μ) :
    Rows.modes D P ((a:ℂ) • Z) i = (a:ℂ) • Rows.modes D P Z i := by
  rw [Rows.modes,Rows.residual,Rows.modes,Rows.residual,Matrix.smul_mul,Matrix.mul_smul,
    smul_comm (Rows.half _),smul_sub]

omit [DecidableEq μ] in
lemma pairing_smul (A B : Op μ) (a : ℝ) :
    (Rows.pairing ((a:ℂ) • A) ((a:ℂ) • B)).re = a^2 * (Rows.pairing A B).re := by
  rw [Rows.pairing,Rows.pairing,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

lemma energy_smul (D : Energy μ) (P Z : Op μ) (a : ℝ) :
    Rows.energy D P ((a:ℂ) • Z) = a^2 * Rows.energy D P Z := by
  simp only [Rows.energy,Rows.cost_eval,Finset.mul_sum,modes_smul,pairing_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma patch_smul (H : Sample d) (Z : Op H.Space) (a : ℝ) :
    Rows.patch H.energy H.sites ((a:ℂ) • Z) = a^2 * Rows.patch H.energy H.sites Z := by
  simp only [Rows.patch_full,energy_smul,Finset.mul_sum]

end Gibbs.Expense
