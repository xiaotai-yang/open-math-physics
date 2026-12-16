import Gibbs.Feedback.Continuity

/-! # Normalization of a doubled density and a dimension-free deficit estimate -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open CkgGap

lemma root_double (p : A.PosSemidef) : root (A+A) = (↑(Real.sqrt 2) : ℂ) • root A := by
  apply posSemidef_sqrt_unique (psd_real_smul (Real.sqrt_nonneg 2) (root_psd A))
    (root_psd _)
  rw [square (p.add p),Matrix.smul_mul,Matrix.mul_smul,square p,smul_smul,
    ←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat,two_smul]

lemma m_double (p : A.PosSemidef) (X Y : Op μ) : m (A+A) X Y = 2*m A X Y := by
  rw [m,m,root_double p,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat,two_smul,
    Skew.pair,Skew.pair,Matrix.mul_add,trace_add,Complex.add_re,two_mul]

lemma deficit [Nonempty μ] (ρ σ : State μ) (x : ‖X‖ ≤ 1) :
    D ρ.mat σ.mat X X ≤ 6*Real.sqrt (trNorm (ρ.mat - σ.mat)) := by
  have s := compare (ρ.psd.add σ.psd) (σ.psd.add σ.psd) x x (c := 2)
    (by norm_num [trace_add,ρ.trace_mat,σ.trace_mat])
    (by norm_num [trace_add,σ.trace_mat]) (by norm_num)
  rw [m_double σ.psd,add_sub_add_right_eq_sub] at s
  unfold D
  linarith [(le_abs_self _).trans s,(abs_le.mp (continuity ρ σ x x)).1]

end Gibbs.Feedback
