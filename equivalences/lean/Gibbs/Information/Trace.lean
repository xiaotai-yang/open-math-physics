import Gibbs.Information.Dual

/-! # Trace pairing and logarithmic tangents in unnormalized states -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

omit [DecidableEq μ] in
lemma positive_pair (p : 0 ≤ A) (q : 0 ≤ B) : 0 ≤ pair A B := by
  have h := Matrix.nonneg_iff_posSemidef.mp p
  rw [pair,h.isHermitian.eq]
  obtain ⟨Z,e⟩ := CKG.psd_factor h
  rw [e,Matrix.mul_assoc,trace_mul_comm]
  exact Envelope.nonneg ((Matrix.nonneg_iff_posSemidef.mp q).mul_mul_conjTranspose_same Z).nonneg

omit [DecidableEq μ] in
lemma mono_pair (p : 0 ≤ A) (q : B ≤ C) : pair A B ≤ pair A C := by
  have e := positive_pair p (sub_nonneg.mpr q)
  rwa [Skew.sub,sub_nonneg] at e

lemma radial (p : D.PosDef) (B : Op μ) :
    pair D (K D D B) = Envelope.mass B := by
  rw [←adjoint p p,Levels.normalize p,pair,conjTranspose_one,Matrix.one_mul];rfl

lemma le_mass (p : D.PosDef) (a : 0 ≤ B) (h : B ≤ D) :
    metric D D B ≤ Envelope.mass B := by
  rw [metric,←radial p B,Skew.symm B,Skew.symm D]
  exact mono_pair (Loewner.positive p a) h

def divergence (P L : Op μ) := pair P (lg P-lg L) - Envelope.mass (P-L)

lemma divergence_nonneg (p : D.PosDef) (q : S.PosDef) : 0 ≤ divergence D S := by
  rw [divergence,sub_nonneg,←radial p (D-S)]
  exact mono_pair p.posSemidef.nonneg (Loewner.lower p q)

end Gibbs.Information
