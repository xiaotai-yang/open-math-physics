import Gibbs.Layer.Family
import Gibbs.Small.SeedDeviation

/-! # Naturality of the exact continuous CKG generator -/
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

open CKG

lemma evolution (h : E.mat = f D.mat) (t : ℝ) (P : Op μ) :
    f (D.rotate t P) = E.rotate t (f P) := by
  have l (X : Op μ) :
      embedding f (((t:ℂ) • ham 1 D.mat) X) = ((t:ℂ) • ham 1 E.mat) (embedding f X) := by
    rw [ContinuousLinearMap.smul_apply,map_smul,embedding_apply,ham_embed,h,
      ContinuousLinearMap.smul_apply,embedding_apply]
  exact exp_intertwine _ l P

lemma single [Nonempty κ] (h : E.mat = f D.mat) (p : ‖P‖ ≤ 1) (A : Op μ) :
    f (CKG.single D P A) = CKG.single E (f P) (f A) := by
  have z : ((D.modes P).embed f).UnitBound := by
    intro t
    rw [Modes.signal_embed]
    exact (embed_norm _ _).trans (modes_unit D p t)
  have k : ((D.modes P).embed f).Close (E.modes (f P)) 0 := by
    intro t
    rw [Modes.signal_embed,Energy.modes_signal,Energy.modes_signal,evolution h,sub_self,
      norm_zero,zero_mul]
  have u := Modes.action_difference le_rfl z (modes_unit E ((embed_norm f _).trans p)) k (f A)
  rw [mul_zero,zero_mul] at u
  rw [single_modes,single_modes,←Modes.action_embed]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp u)

lemma idle [Nonempty μ] (h : Commute D.mat P) (p : ‖P‖ ≤ 1) :
    CKG.single D P = CKG.single (CKG.flat μ) P := by
  have u := single_difference D p le_rfl (fun b _ => by rw [ham_commute b h.symm,norm_zero,mul_zero])
  rw [mul_zero] at u
  exact sub_eq_zero.mp (norm_le_zero_iff.mp u)


end Gibbs.Layer
