import Gibbs.Lift.Fixed
import Gibbs.FirstOrder.Support
import Gibbs.Production.Positive

/-! # Intertwining at every time with arbitrary spectator memory -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

open FirstOrder
variable {T : Generator ν} {f : Op μ →⋆ₐ[ℂ] Op ν}

lemma transport (h : ∀ X, T (f X) = f (L X)) (t : ℝ) (A : Op μ) :
    flow T t (f A) = f (flow L t A) := by
  let e := f.toAlgHom.toLinearMap.toContinuousLinearMap
  have a : ∀ X, e (((t:ℂ) • L) X) = ((t:ℂ) • T) (e X) := by
    intro X
    change f (((t:ℂ) • L) X) = ((t:ℂ) • T) (f X)
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h,map_smul]
  exact (exp_intertwine e a A).symm

lemma extend (h : ∀ X, T (f X) = f (L X)) (A : Op (μ × κ)) :
    amplify T κ (FirstOrder.extend f κ A) = FirstOrder.extend f κ (amplify L κ A) := by
  induction A using Remote.tensor_induction with
  | zero => simp
  | add X Y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | tensor X Y => rw [extend_tensor,amplify_tensor,h,amplify_tensor,extend_tensor]

lemma transported (h : ∀ X, T (f X) = f (L X)) {t : ℝ}
    {ρ σ : State (ν × κ)} (y : Evolves (amplify T κ) t ρ σ) :
    Evolves (amplify L κ) t (ρ.onAlgebra (FirstOrder.extend f κ))
      (σ.onAlgebra (FirstOrder.extend f κ)) := by
  intro X
  rw [State.onAlgebra_mean,State.onAlgebra_mean,y,transport (extend h)]

end Gibbs.Lift
