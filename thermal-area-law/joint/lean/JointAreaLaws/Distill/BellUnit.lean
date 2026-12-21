import JointAreaLaws.Distill.Capacity

/-! Calibration. A normalized Bell pair has exactly log 2 nats of
distillable entanglement in the operational model. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs Matrix
open scoped ENNReal ComplexOrder

def unitKet : Vec B2 B2 := ((√2:ℂ)⁻¹) • epr B2

theorem unit_mass : mass unitKet = 1 := by
  rw [unitKet,mass_scale,epr_mass,ZMod.card,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),inv_pow,sq_sqrt (by norm_num)]
  norm_num

def onePair : Mix B2 B2 Unit := ⟨fun _ => 1,fun _ => zero_le_one,
  by simp,fun _ => unitKet,fun _ => unit_mass⟩

theorem pair_matrix : onePair.mat = vecMulVec unitKet (star unitKet) := by
  ext x y
  simp [Mix.mat,moment,onePair,vecMulVec]

def bellPair : State (B2 × B2) :=
  State.ofMatrix onePair.mat
    (by rw [pair_matrix];exact posSemidef_vecMulVec_self_star _)
    (by
      rw [pair_matrix,trace_vecMulVec,dotProduct_comm]
      change br unitKet unitKet = 1
      rw [br_self,unit_mass,Complex.ofReal_one])

theorem pair_copies (n : ℕ) (x : Fin n → Unit) :
    (copies (Fin n) onePair).ket x = ((√2:ℂ)⁻¹)^n • epr (Str (Fin n)) := by
  funext z
  change (∏ i,unitKet (z.1 i,z.2 i)) = _
  simp only [unitKet,epr,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]
  by_cases h : z.1=z.2
  · simp [h]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [prod_eq_zero (mem_univ i) (by rw [if_neg hi])]

theorem pair_rate : Achieves bellPair.mat (log 2) := by
  have he : bellPair.mat = onePair.mat := State.ofMatrix_mat _ _ _
  rw [he]
  intro ε hε
  refine ⟨0,fun n _ => ⟨n,le_rfl,?_⟩⟩
  refine distills_of_run onePair (.stop (O := Str (Fin n))) ?_
  refine (le_of_eq (sum_eq_zero ?_)).trans hε.le
  intro i _
  rw [pair_copies]
  have hh : ∀ (c : ℂ),rest (c • epr (Str (Fin n))) = 0 := by
    intro c
    have h := rest_add (0 : Wave (Fin n)) c
    rw [zero_add] at h
    rw [h];simp [rest,br]
  simp only [hh,mass_zero,mul_zero]

theorem ED_bell : ED bellPair = ENNReal.ofReal (log 2) :=
  le_antisymm (by simpa [B2,ZMod.card] using ED_le bellPair) (le_ED pair_rate)

end JointAreaLaws.Distill
