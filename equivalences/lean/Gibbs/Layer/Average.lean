import Gibbs.Layer.Means
import Gibbs.Entropy.Erasure
import Gibbs.Tables.Spatial

/-! # Uncoupled physical Paulis can be averaged in an arbitrary exterior -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

lemma density {D : Energy μ} [Nonempty μ] {P : Op μ} (v : Commute D.mat P) :
    Commute P D.gibbs.mat := by
  have g := v.symm.neg_right.exp_right
  rw [←D.boltzmann] at g
  have l := g.smul_right (D.Z : ℂ)⁻¹
  rwa [smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne'),one_smul] at l

lemma field (h : Copy H K φ) (E : Exterior K.sites V) (u : V ⊆ K.sites)
    {z : K.sites} (j : z.val ∈ V) (g : z.val ∉ H.sites.map φ) (a : Axis) :
    Commute (E.energy K.energy).mat (leftOp K.Space _ (onsite K.sites (z,a))) := by
  rw [Exterior.energy_mat]
  refine Commute.add_left ((h.free g a).map (leftOp K.Space (Bath E.m))) ?_
  have b := E.off u (localOp (singleton_subset_iff.mpr j)
    (renameOp (readBit z.val) (pauli a)))
  rw [localOp_trans] at b
  exact b

lemma fixed (h : Copy H K φ) (E : Exterior K.sites V) (u : V ⊆ K.sites)
    {z : K.sites} (j : z.val ∈ V) (g : z.val ∉ H.sites.map φ) (a : Axis)
    (A : Op K.Space) :
    E.value K.energy A = E.value K.energy (pinch (onsite K.sites (z,a)) A) := by
  let f := leftOp K.Space (Bath E.m)
  let P := onsite K.sites (z,a)
  have sq : f P * f P = 1 := by rw [←map_mul,onsite_square,map_one]
  have b := mean_pinch sq (density (field h E u j g a)) (f A)
  rw [pinch_apply] at b
  change _ = (E.energy K.energy).gibbs.mean (f (pinch P A))
  rw [pinch_apply,map_smul,map_add,map_mul,map_mul]
  exact b


end Gibbs.Layer
