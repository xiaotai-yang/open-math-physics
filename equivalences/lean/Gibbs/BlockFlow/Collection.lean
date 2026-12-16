import Gibbs.BlockFlow.Quadratic

/-! # Sum the block identity over all generators -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.BlockFlow
open Alignment CkgGap Double TraceDual Shift
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {X Y S U V : Op μ} {N M T : Op κ}
  {s t a b c x y r : ℝ} {L : Generator μ} {Q : Generator κ}
  {A B C D J Z : Op (μ × μ)} {P : Op μ} {F : Energy μ}
  {ρ : State ((μ × μ) × κ)} {R : Op ((μ × μ) × κ)}
  {K : Generator (μ × μ)} {W : ι → Op (μ × μ)}
  {Y₀ : Matrix (μ × κ) (μ × ν) ℂ}

open CKG
omit [DecidableEq ι] in
lemma generators (K : ι → Generator μ) (S : Op (μ × κ)) :
    dual (amplify (∑ i, K i) κ) S = ∑ i, dual (amplify (K i) κ) S := by
  apply Recovery.trace_identifies
  intro X
  simp only [amplify_sum,TraceDual.read,ContinuousLinearMap.sum_apply,Matrix.sum_mul,
    Matrix.mul_sum,trace_sum]

omit [DecidableEq ι] in
lemma blocks (V : ι → Op (μ × μ)) (B : Op (μ × μ)) (R : Op ((μ × μ) × κ)) :
    block κ (∑ i, V i) B R = ∑ i, block κ (V i) B R ∧
    block κ B (∑ i, V i) R = ∑ i, block κ B (V i) R := by
  simp only [strip,remove,map_sum,Finset.sum_mul,Matrix.mul_sum,
    conjTranspose_sum,and_self]

lemma single [Nonempty μ] (F : Energy μ) (p : P.IsHermitian)
    (R : Op ((μ × μ) × κ)) (B C : Op (μ × μ)) :
    delta (Synthesis.lifted F P) (CKG.single F P) R (block κ B C) =
      block κ (Lift.bracket (Synthesis.driftOp F P)ᴴ B) C R +
      block κ B (Lift.bracket (Synthesis.driftOp F P)ᴴ C) R +
        ∑ k, extra R B C (Flux.finitePart F P k) :=
  rule (Lift.jumps F _ _) (Synthesis.seed F p).physical R B C

omit [DecidableEq ι] in
lemma sum_delta_gen (K : ι → Generator (μ × μ)) (L : ι → Generator μ)
    (R : Op ((μ × μ) × κ)) (f : Transfer μ κ) :
    delta (∑ i, K i) (∑ i, L i) R f = ∑ i, delta (K i) (L i) R f := by
  simp only [delta,generators,map_sum,sum_sub_distrib]


end Gibbs.BlockFlow
