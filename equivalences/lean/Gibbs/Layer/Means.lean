import Gibbs.Layer.Family
import Gibbs.Quantum.Numerical

/-! # Pullback of a product state, and equality of operator norms -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def extend (i : Λ.map φ ⊆ Q) (ρ : State (Bits Λ)) : State (Bits Q) :=
  (ρ.prod (CKG.flat (Bits (Q \ Λ.map φ))).gibbs).relabel (order i)

lemma reads (i : Λ.map φ ⊆ Q) (ρ : State (Bits Λ)) (A : Op (Bits Λ)) :
    (extend i ρ).mean (put i A) = ρ.mean A := by
  rw [extend,left,State.relabel_mean,State.prod_mean,State.mean_one,mul_one]

lemma norm (i : Λ.map φ ⊆ Q) (A : Op (Bits Λ)) : ‖put i A‖ = ‖A‖ := by
  refine (embed_norm _ _).antisymm ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq,sq,←l2_opNorm_conjTranspose_mul_self,←l2_opNorm_conjTranspose_mul_self,
    ←embed_star,←map_mul]
  refine norm_of_hermitian_tests (posSemidef_conjTranspose_mul_self _).isHermitian
    (norm_nonneg _) fun σ => ?_
  rw [←reads i σ]
  exact State.mean_bound _ _

lemma Copy.read (h : Copy H K φ) (A : Op H.Space) :
    K.target.mean (put h.incl A) = H.target.mean A := by
  have b : K.target.mat = (extend h.incl H.target).mat := h.target
  simpa only [State.mean,←b] using reads h.incl H.target A

lemma Copy.free (h : Copy H K φ) {z : K.sites} (g : z.val ∉ H.sites.map φ) (a : Axis) :
    Commute K.energy.mat (onsite K.sites (z,a)) := by
  rw [h.energy]
  exact onsite_disjoint z a h.incl g _


end Gibbs.Layer
