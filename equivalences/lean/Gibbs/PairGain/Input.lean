import Gibbs.CommonFlow.Sampler

/-! # Separate the gains and the drift of the dual generator -/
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

def out (V : ι → Op μ) (X : Op μ) := ∑ i, V i * X * (V i)ᴴ

omit [DecidableEq ι] in
theorem dual_eq (h : Jumps L B V₀) (X : Op μ) :
    dual L X = out V₀ X + dual (CommonFlow.drift B) X := by
  rw [CommonFlow.drift_dual]
  apply Recovery.trace_identifies
  intro T
  rw [TraceDual.read,h T,out,Matrix.add_mul,Matrix.neg_mul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sum,Matrix.sum_mul,
    trace_add,trace_neg,trace_add,trace_sub,trace_sub,trace_sum,trace_sum]
  have k (i : ι) :
      trace (X * ((V₀ i)ᴴ*T*V₀ i)) = trace (V₀ i*X*(V₀ i)ᴴ*T) := by
    rw [←Matrix.mul_assoc X,trace_mul_comm _ (V₀ i)]
    simp only [Matrix.mul_assoc]
  simp_rw [k]
  rw [Matrix.mul_assoc B X T,trace_mul_comm B]
  simp only [Matrix.mul_assoc]
  ring

omit [DecidableEq ι] in
lemma stationary (h : Jumps L B V₀) (m : Stationary L ρ) :
    out V₀ ρ.mat = B*ρ.mat + ρ.mat*Bᴴ := by
  have k : dual L ρ.mat = 0 := by
    apply Recovery.trace_identifies
    intro X
    rw [TraceDual.read,Matrix.zero_mul,trace_zero]
    exact m X
  rw [dual_eq h,CommonFlow.drift_dual,←sub_eq_add_neg,sub_eq_zero] at k
  exact k

omit [DecidableEq ι] in
lemma sum_gram (h : Jumps L B V₀) (u : L 1 = 0) :
    ∑ i, (V₀ i)ᴴ * V₀ i = Bᴴ+B := by
  simp only [h 1,Matrix.mul_one,Matrix.one_mul,←sub_add_eq_sub_sub,sub_eq_zero] at u
  exact u

end Gibbs.PairGain
