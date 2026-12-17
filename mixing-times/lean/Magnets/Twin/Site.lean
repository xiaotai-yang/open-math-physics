import Magnets.Twin.Swap

/-! # A one-site swap is a short Pauli sum -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

lemma bit_entry (a b c d : Bool) :
    (if b = c ∧ a = d then (1:ℂ) else 0) =
      (1/2:ℂ) * ((1 : Op Bool) a c * (1 : Op Bool) b d +
      ∑ i : Axis, pauli i a c * pauli i b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three,pauli,one_apply,Complex.I_mul_I,show (2:Axis)≠0 by decide,show (2:Axis)≠1 by decide]

lemma take_eq (x : Λ) (a b c : Bits Λ) :
    Patch.takeBits {x.val} a b = c ↔ AgreeOff {x.val} a c ∧ b x = c x := by
  constructor
  · intro e
    subst c
    refine ⟨fun i h => ?_,?_⟩
    · simp only [Patch.takeBits,if_neg h]
    simp [Patch.takeBits]
  rintro ⟨h,k⟩
  funext i
  by_cases l : i.val ∈ ({x.val} : Region _)
  · rw [show i=x from Subtype.ext (mem_singleton.mp l)]
    simp [Patch.takeBits,k]
  simp only [Patch.takeBits,if_neg l,h i l]

lemma site_swap (x : Λ) :
    sw Λ {x.val} = (1/2:ℂ) • (1 + ∑ i : Axis, onsite Λ (x,i) ⊗ₖ onsite Λ (x,i)) := by
  classical
  have m : (1 : Op (Patch.Rep Λ)) = atSite x 1 ⊗ₖ atSite x 1 := by
    rw [map_one,one_kronecker_one]
  rw [m]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  have k : Patch.exchange Λ {x.val} (a,b) = (c,d) ↔
      (AgreeOff {x.val} a c ∧ b x = c x) ∧ (AgreeOff {x.val} b d ∧ a x = d x) := by
    rw [← take_eq,← take_eq]
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  simp only [sw,Patch.perm,submatrix_apply,Equiv.refl_apply,one_apply,k,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sum_apply,
    kronecker_apply,onsite,atSite_apply]
  by_cases u : AgreeOff {x.val} a c <;> by_cases v : AgreeOff {x.val} b d
  · simp only [u,v,if_true,true_and]
    exact bit_entry _ _ _ _
  all_goals simp [u,v]

end Magnets.Twin
