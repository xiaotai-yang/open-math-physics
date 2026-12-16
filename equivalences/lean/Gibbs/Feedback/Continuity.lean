import Gibbs.Feedback.Changed

/-! # Powers–Størmer controls the real KMS pairing in trace distance -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open CkgGap

lemma root_fn (p : A.PosSemidef) : root A = hermFn p.1 Real.sqrt :=
  posSemidef_sqrt_unique (hermFn_posSemidef p.1 (fun _ => Real.sqrt_nonneg _)) (root_psd A)
    ((square p).trans (hermFn_sqrt_sq p).symm)

lemma hs_delta [Nonempty μ] (p : A.PosSemidef) (q : B.PosSemidef) :
    matHsNorm (root A - root B) ≤ Real.sqrt (trNorm (A-B)) := by
  rw [root_fn p,root_fn q,matHsNorm]
  exact Real.sqrt_le_sqrt (powers_stormer p q)

lemma norm_pair (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (U V : Op μ) :
    |Skew.pair (U*X) (Y*V)| ≤ matHsNorm U * matHsNorm V := by
  apply (Skew.cauchy _ _).trans
  exact mul_le_mul ((hsR _ _).trans (mul_le_of_le_one_right (matHsNorm_nonneg _) x))
    ((hsL _ _).trans (mul_le_of_le_one_left (matHsNorm_nonneg _) y))
    (matHsNorm_nonneg _) (matHsNorm_nonneg _)

lemma compare [Nonempty μ] (p : A.PosSemidef) (q : B.PosSemidef)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (a : (trace A).re ≤ c^2) (b : (trace B).re ≤ c^2)
    (r : 0 ≤ c) :
    |m A X Y - m B X Y| ≤ 2*c*Real.sqrt (trNorm (A-B)) := by
  have l : matHsNorm (root A) ≤ c := by nlinarith [trace_mass p]
  have k : matHsNorm (root B) ≤ c := by nlinarith [trace_mass q]
  have e : m A X Y - m B X Y =
      Skew.pair ((root A - root B)*X) (Y*root A) +
      Skew.pair (root B * X) (Y*(root A - root B)) := by
    rw [m_pair,m_pair,Matrix.sub_mul,Matrix.mul_sub,Skew.symm (_-_),
      Skew.sub,Skew.sub,Skew.symm (Y*_ ) _,Skew.symm (Y*_) _]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply (add_le_add (norm_pair x y _ _) (norm_pair x y _ _)).trans
  have s := hs_delta p q
  exact (add_le_add (mul_le_mul s l (matHsNorm_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul k s (matHsNorm_nonneg _) r)).trans_eq (by ring)

lemma continuity [Nonempty μ] (ρ σ : State μ) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    |m ρ.mat X Y - m σ.mat X Y| ≤ 2*Real.sqrt (trNorm (ρ.mat - σ.mat)) := by
  simpa only [mul_one] using compare ρ.psd σ.psd x y (c := 1)
    (by simp [ρ.trace_mat]) (by simp [σ.trace_mat]) zero_le_one

end Gibbs.Feedback
