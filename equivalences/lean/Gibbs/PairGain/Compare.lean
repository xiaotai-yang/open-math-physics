import Gibbs.PairGain.Squares

/-! # Compare the deposited square and the physical gain with a single column estimate -/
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

omit [DecidableEq μ] [DecidableEq ι] in
lemma compare (b : (∑ i, B₀ i*(B₀ i)ᴴ) ≤ 1) (Y : Matrix μ κ ℂ) (V : ι → Op μ) :
    let S := Y*Yᴴ
    let O := out V S
    let E := error V B₀ Y
    E ≤ (O + S) + (O + S) ∧ O ≤ (E + S) + (E + S) := by
  let U := fun i => V i * Y
  let W := fun i => Y * B₀ i
  have y := cols b Y
  have v := double U W
  have k := double (fun i => U i - W i) (fun i => -W i)
  have z : sq (fun i => -W i) = sq W := by
    exact sum_congr rfl fun i _ => by rw [conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg]; abel
  rw [z] at k
  simp only [sub_neg_eq_add,sub_add_cancel] at k
  dsimp only
  unfold error
  rw [←input]
  exact ⟨v.trans (add_le_add (add_le_add le_rfl y) (add_le_add le_rfl y)),
    k.trans (add_le_add (add_le_add le_rfl y) (add_le_add le_rfl y))⟩

omit [DecidableEq ι] [DecidableEq μ] in
lemma out_add (V : ι → Op μ) (S R : Op μ) :
    out V (S+R) = out V S + out V R := by
  simp only [out,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]

omit [DecidableEq ι] [DecidableEq μ] in
lemma out_nn (V : ι → Op μ) (g : 0 ≤ R) : 0 ≤ out V R :=
  sum_nonneg fun _ _ =>
    ((Matrix.nonneg_iff_posSemidef.mp g).mul_mul_conjTranspose_same _).nonneg

end Gibbs.PairGain
