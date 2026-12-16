import Gibbs.PairGain.Mirror

/-! # Both total squares are contractions for a Hermitian seed -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.PairGain
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}
open CommonFlow Synthesis
variable {V₀ : ι → Op μ} {B₀ : ι → Op κ}
  {D₀ : Energy μ} {P : Op μ} {ρ : State μ}

open CKG
local instance : CStarAlgebra (Op μ) where

def gram (D : Energy μ) (P : Op μ) := (D.modes P).lossᴴ + (D.modes P).loss

lemma gram_eq (D : Energy μ) (P : Op μ) :
    gram D P = Modes.pair coeff (D.modes P) (D.modes P) 1 := by
  have w := CKG.single_unital D P
  rw [single_modes,Modes.action,mul_one,one_mul,←sub_add_eq_sub_sub,sub_eq_zero] at w
  exact w.symm

lemma gram_le (D : Energy μ) (v : ‖P‖ ≤ 1) : gram D P ≤ 1 := by
  have u : 0 ≤ gram D P := by
    rw [gram,←sum_gram ((frame D).jumps P) (single_unital D P)]
    exact sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg
  rw [←CStarAlgebra.norm_le_one_iff_of_nonneg _ u,gram_eq]
  exact ((D.modes P).pair_norm_drop.trans (Modes.bounded_diagonal _ (modes_unit D v))).trans_eq
    (one_pow _)

lemma partner [Nonempty μ] (D : Energy μ) (p : P.IsHermitian) :
    ∑ i, (D.slide (1/2) ((frame D).list P i)) *
      (D.slide (1/2) ((frame D).list P i))ᴴ = gram D P := by
  apply transport ((frame D).jumps P) (single_stationary D p) D.faithful
  · exact fun i => Binning.row_root D _
  exact (Binning.row_root D _).trans (congrArg _ (mirror D P))

end Gibbs.PairGain
