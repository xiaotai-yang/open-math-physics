import Gibbs.Layer.Memory

/-! # Extending an entangled input by the normalized trace state -/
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

def input (i : Λ.map φ ⊆ Q) (ρ : State (Bits Λ × κ)) : State (Bits Q × κ) :=
  (ρ.prod (CKG.flat (Bits (Q \ Λ.map φ))).gibbs).relabel (attach (order i) κ)

lemma faithful (i : Λ.map φ ⊆ Q) {S : State (Bits Λ × κ)} (h : S.Faithful) :
    (input i S).Faithful := fun _ => (S.prod_faithful _ h (Energy.faithful _)) _

lemma original (i : Λ.map φ ⊆ Q) (S : State (Bits Λ × κ)) (X : Op (Bits Λ × κ)) :
    (input i S).mean (liftOp i κ X) = S.mean X := by
  rw [input,liftOp,onFactor_apply,State.relabel_mean,State.prod_mean,State.mean_one,mul_one]

lemma marginal (i : Λ.map φ ⊆ Q) {S : State (Bits Λ × κ)} (h : S.Marginal σ) :
    (input i S).Marginal σ := by
  intro X
  have b := original i S ((1 : Op (Bits Λ)) ⊗ₖ X)
  rw [lift_tensor,map_one] at b
  exact b.trans (h X)

lemma Copy.product (h : Copy H K φ) (σ : State κ) :
    (K.target.prod σ).mat = (input h.incl (H.target.prod σ)).mat := by
  rw [State.prod_mat,h.target,input,State.relabel_mat,State.prod_mat,State.relabel_mat,
    State.prod_mat,State.prod_mat]
  ext x y : 1
  simp only [submatrix_apply,kroneckerMap_apply,attach,Equiv.coe_fn_mk]
  exact mul_right_comm _ _ _


end Gibbs.Layer
