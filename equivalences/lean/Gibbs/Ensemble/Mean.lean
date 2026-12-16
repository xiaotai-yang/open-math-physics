import Gibbs.Ensemble.Bound

/-! # Affine terms cancel when one subtracts the divergence of the mean -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def average (a : ι → ℝ) (S : ι → Op μ) := ∑ i, (a i:ℂ) • S i
def negEntropy (S : Op μ) := pair S (lg S)

omit [DecidableEq μ] [DecidableEq ι] in
lemma linear (a : ι → ℝ) (S : ι → Op μ) (L : Op μ) :
    pair (average a S) L = ∑ i, a i * pair (S i) L := by
  simp only [average,pair,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
    smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq μ] [DecidableEq ι] in
lemma mass (a : ι → ℝ) (S : ι → Op μ) :
    Envelope.mass (average a S) = ∑ i, a i * Envelope.mass (S i) := by
  simp only [average,Envelope.mass,trace_sum,trace_smul,Complex.re_sum,smul_eq_mul,
    Complex.re_ofReal_mul]

omit [DecidableEq ι] in
lemma exact_difference {a : ι → ℝ} (p : ∑ i, a i = 1) (S : ι → Op μ) (L : Op μ) :
    (∑ i, a i * negEntropy (S i)) - negEntropy (average a S) =
      (∑ i, a i * Information.divergence (S i) L) -
        Information.divergence (average a S) L := by
  simp only [Information.divergence,negEntropy,Skew.sub,Envelope.sub,mul_sub,
    sum_sub_distrib,←linear,←mass,←Finset.sum_mul,p,one_mul]
  abel

end Gibbs.Ensemble
