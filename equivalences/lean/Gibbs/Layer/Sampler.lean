import Gibbs.Layer.Covariance
import Gibbs.Layer.Means
import Gibbs.CKG.Shells

/-! # Intertwining the physical sampler on the active subalgebra -/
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

lemma Copy.active (h : Copy H K φ) (x : H.sites) (j : Axis) (A : Op H.Space) :
    put h.incl (H.atSeed x j A) = K.atSeed (point h.incl x) j (put h.incl A) := by
  have b : put h.incl (onsite H.sites (x,j)) = onsite K.sites (point h.incl x,j) :=
    point_sub _ _ _
  rw [Sample.atSeed,Sample.atSeed,single h.energy (onsite_norm _ _).le,b]

lemma Copy.inactive (h : Copy H K φ) {z : K.sites} (g : z.val ∉ H.sites.map φ)
    (j : Axis) (A : Op H.Space) : K.atSeed z j (put h.incl A) = 0 := by
  have b : Commute (put h.incl A) (onsite K.sites (z,j)) := onsite_disjoint z j h.incl g _
  rw [Sample.atSeed,idle (h.free g j) (onsite_norm _ _).le,
    CKG.flat_action (onsite_hermitian _ _) (onsite_square _ _),←b.eq,mul_assoc,
    onsite_square,mul_one,sub_self,smul_zero]

theorem Copy.sampler (h : Copy H K φ) (A : Op H.Space) :
    put h.incl (H.sampler A) = K.sampler (put h.incl A) := by
  rw [H.sampler_sum,K.sampler_sum]
  simp only [ContinuousLinearMap.sum_apply,map_sum]
  refine Fintype.sum_of_injective _ (point_injective h.incl) _ _ ?_ ?_
  · intro z g
    exact sum_eq_zero fun j _ => h.inactive (mt (point_mem h.incl z).mp g) j A
  intro x
  exact sum_congr rfl fun j _ => h.active x j A


end Gibbs.Layer
