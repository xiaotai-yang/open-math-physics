import Gibbs.PairGain.Operator

/-! # All other centers contribute with the same sign -/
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
open CompactChange
variable {d : ℕ} {H₀ : Sample d}
  {η : State (Block H₀ × κ)} {Y₀ : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}
  {X₀ : Op (H₀.Space × κ)} {P₀ : Op H₀.Space} {i : H₀.sites}

omit [DecidableEq ι] in
lemma add_up (L : ι → Generator μ) (S R : Op μ) :
    dissipation (∑ i, L i) S R = ∑ i, dissipation (L i) S R := by
  have t (A : Op μ) : dual (∑ i, L i) A = ∑ i, dual (L i) A := by
    apply Recovery.trace_identifies
    intro X
    simp only [TraceDual.read,ContinuousLinearMap.sum_apply,Matrix.sum_mul,
      Matrix.mul_sum,trace_sum]
  simp only [dissipation,KernelFlow.change,t,Deposit.pairing,sum_neg_distrib,sum_add_distrib]

def seedCost (H : Sample d) (S R : Op (H.Space × κ)) (j : H.sites × Axis) :=
  dissipation (amplify (CKG.single H.energy (onsite H.sites j)) κ) S R

lemma site_le {A : Op (H₀.Space × κ)} (f : A.PosDef) (g : 0 ≤ X₀) (i : H₀.sites) :
    (∑ j : Axis, seedCost H₀ A X₀ (i,j)) ≤
      dissipation (amplify H₀.sampler κ) A X₀ := by
  have k : (∑ j : Axis, seedCost H₀ A X₀ (i,j)) ≤ ∑ j, seedCost H₀ A X₀ j := by
    rw [Fintype.sum_prod_type]
    have n (x : H₀.sites) (j : Axis) : 0 ≤ seedCost H₀ A X₀ (x,j) :=
      dissipation_nn (CommonFlow.seed H₀.energy (onsite H₀.sites (x,j))) f g
    exact single_le_sum (fun x _ => sum_nonneg fun j _ => n x j) (mem_univ i)
  rw [Sample.sampler,CKG.generator,amplify_sum,add_up]
  exact k

end Gibbs.PairGain
