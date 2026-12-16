import Gibbs.Trial.Represent

/-! # The divergence as a mixed pairing -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma divergence_pair (p : D.PosDef) (q : S.PosDef) :
    Information.divergence S D = pair (S-D) (K D S S - 1) := by
  rw [Skew.sub _ (K D S S),←adjoint p q,Loewner.sub p q,Information.divergence]
  have e : K D S S - K D S D = lg S - lg D := by
    rw [←neg_sub,←Loewner.sub p q,Loewner.difference p q,neg_sub]
  rw [e,Skew.symm _ S,Skew.symm (S-D),pair,pair,conjTranspose_one,Matrix.one_mul]
  rfl

def remainderWeight (x y : ℝ) := ∫ t in (0:ℝ)..1, decay t * (affine x y t)⁻¹

lemma factors (p : L.mat.PosDef) (q : P.mat.PosDef) (i j : μ) :
    Levels.read L P (K L.mat P.mat P.mat - 1) i j =
    (remainderWeight (L.E i) (P.E j):ℂ) * Levels.read L P (P.mat-L.mat) i j := by
  have u : Levels.read L P P.mat i j = Levels.read L P 1 i j * (P.E j:ℂ) := by
    have k := Twins.last L P (1:Op μ) P.mat
    rw [Matrix.one_mul,Energy.toBasis_mat] at k
    rw [k,mul_diagonal]
  have v : Levels.read L P L.mat i j = (L.E i:ℂ) * Levels.read L P 1 i j := by
    have k := Twins.coordinate L P L.mat (1:Op μ)
    rw [Matrix.mul_one,Energy.toBasis_mat] at k
    rw [k,diagonal_mul]
  have k : (remainderWeight (L.E i) (P.E j):ℂ) * ((P.E j:ℂ)-(L.E i:ℂ)) =
      (P.E j:ℂ)*(Loewner.slope (L.E i) (P.E j):ℂ)-1 := by
    exact_mod_cast remainder (Levels.real_pos p i) (Levels.real_pos q j)
  rw [Twins.read_sub,Twins.read_sub,Matrix.sub_apply,Matrix.sub_apply,Levels.coeff p q,u,v]
  linear_combination - Levels.read L P 1 i j * k

end Gibbs.Trial
