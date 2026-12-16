import Gibbs.Feedback.Roots

/-! # The real symmetric KMS form on arbitrary matrix tests -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
def m (A X Y : Op μ) := Skew.pair X (root A * Y * root A)

lemma m_pair (A X Y : Op μ) : m A X Y = Skew.pair (root A * X) (Y * root A) := by
  rw [m,Skew.switch,root_star,Matrix.mul_assoc]

lemma sym (A X Y : Op μ) : m A X Y = m A Y X := by
  rw [m,m,Skew.symm,Skew.pair,Skew.pair,conjTranspose_mul,conjTranspose_mul,root_star,
    Matrix.mul_assoc (root A)]
  rw [Matrix.trace_mul_comm (root A)]
  simp only [Matrix.mul_assoc]

lemma m_pos (A X : Op μ) : 0 ≤ m A X X := by
  obtain ⟨R,h⟩ := CKG.psd_factor (root_psd A)
  have t := ((root_psd A).conjTranspose_mul_mul_same X).mul_mul_conjTranspose_same R
  rw [m,Skew.pair,← Matrix.mul_assoc,← Matrix.mul_assoc]
  apply (Complex.nonneg_iff.mp ?_).1
  calc
    _ ≤ _ := t.trace_nonneg
    _ = _ := by rw [trace_mul_cycle,← h,trace_mul_comm]

lemma m_sub (A X Y Z : Op μ) : m A X (Y-Z) = m A X Y - m A X Z := by
  rw [m,m,m,Matrix.mul_sub,Matrix.sub_mul,Skew.sub]

lemma sub_m (A X Y Z : Op μ) : m A (X-Y) Z = m A X Z - m A Y Z := by
  rw [sym,m_sub,sym A Z X,sym A Z Y]

lemma m_add (A X Y Z : Op μ) : m A X (Y+Z) = m A X Y + m A X Z := by
  rw [m,m,m,Matrix.mul_add,Matrix.add_mul,Skew.pair,Skew.pair,Skew.pair,
    Matrix.mul_add,trace_add,Complex.add_re]

lemma m_scale (A X Y : Op μ) (t : ℝ) : m A X ((t:ℂ) • Y) = t*m A X Y := by
  rw [m,m,Matrix.mul_smul,Matrix.smul_mul,Skew.pair,Skew.pair,Matrix.mul_smul,
    trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

lemma m_diff (A X Y : Op μ) :
    m A (X-Y) (X-Y) = m A X X + m A Y Y - 2*m A X Y := by
  rw [m_sub,sub_m,sub_m,sym A Y X]
  ring

lemma polarization (A X Y : Op μ) :
    2*m A X Y ≤ m A X X + m A Y Y := by
  have h := m_pos A (X-Y)
  rw [m_diff] at h
  exact sub_nonneg.mp h

end Gibbs.Feedback
