import Gibbs.Layer.Extend
import Gibbs.Weighted.Physical

/-! # The relative entropy and its production are exactly invariant -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
variable {D : Energy μ} {E : Energy κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {P : Op μ}
variable {ρ τ : State (H.Space × κ)} {σ : State κ}

lemma Copy.logarithm (h : Copy H K φ) (j : ρ.Faithful) (o : σ.Faithful) :
    (input h.incl ρ).eval log - (K.target.prod σ).eval log =
      liftOp h.incl κ (ρ.eval log - (H.target.prod σ).eval log) := by
  have u := H.target.prod_faithful σ H.faithful o
  rw [State.eval_congr _ _ (h.product σ),input,input,State.relabel_eval,State.relabel_eval,
    Flux.product j (Energy.faithful _),Flux.product u (Energy.faithful _),
    map_sub]
  simp only [submatrix_add,Pi.add_apply,add_sub_add_right_eq_sub]
  rfl

lemma Copy.entropy (h : Copy H K φ) (j : ρ.Faithful) (o : σ.Faithful) :
    (input h.incl ρ).entropy (K.target.prod σ) = ρ.entropy (H.target.prod σ) := by
  rw [State.entropy,h.logarithm j o,original,State.entropy]

theorem Copy.production (h : Copy H K φ) (j : ρ.Faithful) (o : σ.Faithful) :
    Weighted.production K σ (input h.incl ρ) = Weighted.production H σ ρ := by
  rw [Weighted.production,Production.rate,h.logarithm j o,←h.amplified,original]
  rfl


end Gibbs.Layer
