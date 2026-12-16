import Gibbs.BlockFlow.Rule

/-! # The finite jump list integrates every bilinear block test -/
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

def Sums (F : Energy μ) (P : Op μ) (f : Op (μ × μ) → ℂ) : Prop :=
  Integrable (fun u => f (Binning.row F P u)) ∧
  (∫ u, f (Binning.row F P u)) = ∑ k, f (Flux.finitePart F P k)

lemma Sums.sub {f g : Op (μ × μ) → ℂ} (a : Sums F P f) (b : Sums F P g) :
    Sums F P (fun W => f W - g W) :=
  ⟨a.1.sub b.1,by rw [integral_sub a.1 b.1,a.2,b.2,sum_sub_distrib]⟩

lemma sums (F : Energy μ) (P : Op μ) (R : Op ((μ × μ) × κ)) (X : Op (μ × κ))
    (f g : Op (μ × μ) →ₗ[ℂ] Op (μ × μ)) :
    Sums F P (fun W => trace (block κ (f W) (g W) R * X)) := by
  let T := (Production.tr ((μ × μ) × κ)).comp (LinearMap.mulLeft ℂ R).toContinuousLinearMap
  let e := (leftOp (μ × μ) κ).toLinearMap
  let m := Binning.residualMap F
  have h := (Synthesis.frame F).polar P (e.comp (g.comp m)) (e.comp (f.comp m)) (channel μ κ X)
  simp only [Sums,block,input_read,Binning.row_map]
  exact ⟨T.integrable_comp h.1,(T.integral_comp_comm h.1).trans
    (by rw [h.2,map_sum];rfl)⟩


end Gibbs.BlockFlow
