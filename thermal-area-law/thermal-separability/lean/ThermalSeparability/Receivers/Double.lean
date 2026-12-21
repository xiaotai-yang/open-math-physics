import ThermalSeparability.Receivers.Split

/-! The prediction operates only on the chosen memory. The original
receivers pass through unchanged. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Predict
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {R W B Y I : Type} [Fintype R] [Fintype W] [Fintype B]
  [Fintype Y] [Fintype I] [DecidableEq R] [DecidableEq W] [DecidableEq B]
  [DecidableEq Y] [DecidableEq I]

theorem via_outer_info {V : Matrix Y B ℂ} (h : Vᴴ * V = 1)
    (τ : State ((R × W) × B)) :
    mutualInfo (ungroup (via τ (lift_isometry (R × W) h))) =
      mutualInfo (ungroup τ) := by
  have e : (ungroup (via τ (lift_isometry (R × W) h))).mat =
      (via (ungroup τ) (lift_isometry R (lift_isometry W h))).mat := by
    rw [ungroup,State.relabel_mat,via_mat,via_mat,ungroup,State.relabel_mat]
    ext ⟨r,⟨a,i⟩⟩ ⟨s,⟨b,j⟩⟩ : 1
    simp only [submatrix_apply,spectator_entry,Equiv.prodAssoc_symm_apply]
    simp [Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,ite_mul,
      apply_ite (starRingEnd ℂ),mul_ite]
  exact (mi_congr e).trans (via_info _ (lift_isometry W h))

theorem discard_outer_info (τ : State ((R × W) × Y × I)) :
    mutualInfo (ungroup (pairLeft τ)) ≤ mutualInfo (ungroup τ) := by
  let e := Equiv.prodAssoc W Y I
  have h : (ungroup (pairLeft τ)).mat = (pairLeft (onRight (ungroup τ) e)).mat := by
    ext i j : 1
    rw [ungroup,State.relabel_mat,submatrix_apply,pairLeft_mat,pairLeft_mat]
    simp only [onRight,ungroup,State.relabel_mat]
    rfl
  rw [mi_congr h]
  exact (pairLeft_info _).trans_eq (onRight_info _ e)

theorem side_output (τ : State ((R × W) × B)) {T : Op (B × Y)}
    (hp : T.PosSemidef) (he : matPtrace2 T = 1) :
    ∃ γ : State ((R × W) × Y), γ.mat = send T τ.mat ∧ (left γ).mat = (left τ).mat ∧
      mutualInfo (ungroup γ) ≤ mutualInfo (ungroup τ) := by
  obtain ⟨U,hU⟩ := psd_gram hp
  have h : (kraus U)ᴴ * kraus U = 1 := by rw [kraus_norm,hU,he]
  refine ⟨pairLeft (via τ (lift_isometry (R × W) h)), ?_,
    (pairLeft_ref _).trans (via_right_preserves τ h).1,
    (discard_outer_info _).trans_eq (via_outer_info h τ)⟩
  exact (send_kraus U τ h).symm.trans (congrArg (fun Z => send Z τ.mat) hU)

theorem ungroup_pairLeft (τ : State ((R × W) × B)) :
    (pairLeft (ungroup τ)).mat = (left τ).mat := by
  rw [pairLeft,ungroup,(show (τ.relabel (Equiv.prodAssoc R W B).symm).relabel
    (Equiv.prodAssoc R W B) = τ from τ.relabel_cancel _)]

theorem ungroup_pairRight (τ : State ((R × W) × B)) :
    (pairRight (ungroup τ)).mat = (rimState τ).mat := by
  ext i j : 1
  rw [pairRight_mat,ungroup,State.relabel_mat,rimState,left_mat,State.relabel_mat]
  rfl

theorem output_reduce (ρ : State ((R × B) × W)) (γ : State ((R × W) × Y))
    (T : Op (B × Y))
    (he : γ.mat = send T (ρ.relabel (outerEquiv R B W).symm).mat) :
    (rimState γ).mat = send T (left ρ).mat := by
  ext ⟨i,a⟩ ⟨j,c⟩ : 1
  simp only [rimState,left_mat,State.relabel_mat,he,matPtrace2,submatrix_apply,send,
    of_apply,outerEquiv,Equiv.coe_fn_symm_mk, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

namespace Receivers

theorem double {ρ : State ((R × B) × W)} (hp : ρ.Faithful) (t : ℝ) :
    ∃ ν : State (R × W × W),
      mutualInfo ν ≤ mutualInfo (ungroup ρ) ∧ (pairLeft ν).mat = (rimState ρ).mat ∧
      (pairRight ν).mat = output ρ t := by
  let τ := ρ.relabel (outerEquiv R B W).symm
  have ht := localChoi_trace (same_middle ρ) (faithful_right (faithful_left hp)) (edge_re t)
  obtain ⟨γ,hγ,hleft,hm⟩ := side_output τ (localChoi_psd _ _ _) ht
  refine ⟨ungroup γ,?_,(ungroup_pairLeft γ).trans hleft,
    (ungroup_pairRight γ).trans (output_reduce ρ γ _ hγ)⟩
  have h : (ungroup τ).mat = (onRight (ungroup ρ) (Equiv.prodComm W B)).mat := by
    simp only [ungroup,onRight,τ,State.relabel_mat];rfl
  exact hm.trans_eq ((mi_congr h).trans (onRight_info _ _))

end Receivers
end ThermalSeparability
