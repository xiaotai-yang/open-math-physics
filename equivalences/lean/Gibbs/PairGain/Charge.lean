import Gibbs.PairGain.Test

/-! # Charge every jump at the center to the same correction -/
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
variable {R M₀ : Op μ} {T₁ : ι → Matrix μ κ ℂ}

omit [DecidableEq μ] in
lemma twice (y : X ≤ (A+B)+(A+B)) (p : 0 ≤ G) :
    pair X G ≤ 2 * (pair A G + pair B G) := by
  rw [Skew.symm]
  refine (mono_pair p y).trans_eq ?_
  rw [Skew.symm,Skew.add,Skew.add,two_mul]

omit [DecidableEq ι] in
lemma correction (m : (∑ i, (V₀ i)ᴴ * V₀ i) ≤ 1) (g : 0 ≤ R)
    (p : S.PosDef) (e : 0 ≤ X) (w : X ≤ R)
    (c : out V₀ S ≤ (X+S)+(X+S)) :
    pair (out V₀ (S+R)) (slack (S+R) S) ≤ 5 * Envelope.mass R := by
  have z := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have h := KernelFlow.order z p.posSemidef.nonneg (le_add_of_nonneg_right g)
  rw [out_add,Skew.add]
  have t := (test_le (out_nn V₀ g) le_rfl h.2).trans (mass_out m g)
  linarith only [t,twice c h.1,test_le e w h.2,toll p g]

omit [DecidableEq ι] in
lemma costs (m : (∑ i, (V₀ i)ᴴ * V₀ i) ≤ 1) (g : 0 ≤ R)
    (p : S.PosDef) (e : 0 ≤ X) (w : X ≤ R)
    (c : X ≤ (out V₀ S + S) + (out V₀ S + S))
    (d : out V₀ S ≤ (X+S)+(X+S)) :
    pair X (lg (S+R)-lg S) ≤ 2 * (-change (S+R) S (out V₀ (S+R)) (out V₀ S)) +
      12 * Envelope.mass R := by
  have z := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have h := sub_nonneg.mpr (logarithm_mono z p (le_add_of_nonneg_right g))
  have a := twice c h
  rw [change,Skew.sub (out V₀ S)]
  rw [Skew.sub (out V₀ S)] at a
  linarith only [a,Information.excess p g,correction m g p e w d]

end Gibbs.PairGain
