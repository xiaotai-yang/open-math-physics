import Magnets.Ward.Stream

/-! # Removing a qubit commutes with the infinitesimal spin action -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}

lemma pinch_dual {ι : Type} [Fintype ι] [DecidableEq ι] (U A B : Op ι) :
    trace (B * pinch U A) = trace (pinch U B * A) := by
  rw [pinch_apply,pinch_apply,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.add_mul,trace_smul,trace_smul,trace_add,trace_add,
    ← Matrix.mul_assoc B (U * A),trace_mul_comm _ U]
  simp only [Matrix.mul_assoc]

lemma all_axis (i : Λ) (p : CentralAt i A) (a : Axis) : Commute A (onsite Λ (i,a)) := by
  have h : Central {i.val} A := by
    intro j m
    rwa [show j = i from Subtype.ext (mem_singleton.mp m)]
  exact h.commutes (singleton_subset_iff.mpr i.property) _

open scoped ComplexOrder in
lemma twirl_kill (i : Λ) (a : Axis) (A : Op (Bits Λ)) :
    twirl i (onsite Λ (i,a) ◃ₘ A) = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  generalize (twirl i (onsite Λ (i,a) ◃ₘ A))ᴴ = B
  rw [twirl,ContinuousLinearMap.comp_apply,pinch_dual,pinch_dual]
  let U := pinch (onsite Λ (i,0)) (pinch (onsite Λ (i,2)) B)
  have s : CentralAt i U := by
    refine ⟨commute_pinched (onsite_square _ _) _,
      commute_pinch_anti (commute_pinched (onsite_square _ _) _) ?_⟩
    rw [onsite_anti]
    module
  change trace (U * _) = 0
  rw [turn,Matrix.mul_smul,Matrix.mul_sub,trace_smul,trace_sub,
    ← Matrix.mul_assoc U,← Matrix.mul_assoc U A,trace_mul_comm (U*A),
    ← Matrix.mul_assoc,(all_axis i s a).eq,sub_self,smul_zero]

lemma pinch_out {ι : Type} [Fintype ι] [DecidableEq ι] {U V : Op ι}
    (p : Commute U V) (A : Op ι) :
    pinch V (U ◃ₘ A) = U ◃ₘ pinch V A := by
  rw [turn,turn,map_smul,pinch_apply,pinch_apply,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_assoc V U,p.symm.eq]
  simp only [Matrix.mul_assoc,p.eq]
  rw [← Matrix.mul_assoc V U,p.symm.eq,Matrix.mul_assoc]
  module

lemma twirl_spin (i : Λ) (a : Axis) (f : Profile) (A : Op (Bits Λ)) :
    twirl i (spin Λ a f ◃ₘ A) = spin Λ a f ◃ₘ twirl i A := by
  rw [spin_def,turn_sumL,turn_sumL,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [turn_smulL,turn_smulL,map_smul]
  by_cases q : j = i
  · rw [q,twirl_kill,turn_comm (all_axis i (twirl_central _ _) _).symm]
  have g : j.val ≠ i.val := fun e => q (Subtype.ext e)
  rw [twirl,ContinuousLinearMap.comp_apply,pinch_out (onsite_commute g _ _),
    pinch_out (onsite_commute g _ _)]
  rfl

lemma twirl_star (i : Λ) (A : Op (Bits Λ)) : (twirl i A)ᴴ = twirl i Aᴴ := by
  simp only [twirl,ContinuousLinearMap.comp_apply,pinch_apply,conjTranspose_smul,
    conjTranspose_add,conjTranspose_mul,(onsite_hermitian _ _).eq,
    Matrix.mul_assoc,Complex.star_def,map_inv₀,map_ofNat]

end Magnets.Ward
