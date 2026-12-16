import Gibbs.Parent.Restriction
import Gibbs.Parent.Region

/-! # Uniform bounds and sharp localization for all seeds at one site -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

def bound (d R : ℕ) (J : ℝ) := 3*comparisonCost (width d R J)

lemma bound_nonneg (d R : ℕ) (J : ℝ) : 0 ≤ bound d R J :=
  mul_nonneg (by norm_num) (comparisonCost_nonneg _)

lemma sum_axis {f : Axis → Op μ} (p : ∀ a, ‖f a‖ ≤ C) : ‖∑ a, f a‖ ≤ 3*C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => p a).trans_eq ?_)
  simp [Axis]

theorem termAt_norm (h : G.mat = total Λ V) (k : RangeOn Λ V R)
    (g : Incident Λ V J) (j : 0 ≤ J) (x : Λ) :
    ‖termAt G x‖ ≤ bound d R J :=
  sum_axis fun a => seed_bound (seed_decay h k g j (x,a))
    (width_pos d R j) (onsite_hermitian _ _) (onsite_norm _ _).le

lemma Movement.site (m : Movement d R J K) (y : 0 < K) (j : 0 ≤ J)
    (h : RangeOn M.sites M.D R) (g : Incident M.sites M.D J)
    (i : S ⊆ M.sites) (x : S) (k : hood M.sites {x.val} (n+R+R) ⊆ S) :
    ‖sites i (termAt (M.piece i) x) - termAt M.energy ⟨x.val,i x.property⟩‖ ≤
      bound d R J * K * exp (-radiusRate d R J*n) := by
  rw [termAt,termAt,map_sum,←sum_sub_distrib,bound,mul_assoc 3,mul_assoc 3,
    mul_assoc (comparisonCost _)]
  exact sum_axis fun a => (m.restrict y j h g i x a k).comparison

end Parent
end Gibbs
