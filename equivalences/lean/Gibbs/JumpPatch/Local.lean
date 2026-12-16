import Gibbs.JumpPatch.Region

/-! # Norm and locality at one site, without the real-time average -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.JumpPatch
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
open Parent Rotation Direct Double Purity Alignment Register
variable [DecidableEq μ] {D : Energy μ} {P X : Op μ} {r T C c b : ℝ}
  {ρ : State (μ × μ)}
open GramLine
variable {d R n m s k : ℕ} {J U : ℝ} {Λ I S : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x : Site d}


def siteSize (d R : ℕ) (J : ℝ) :=
  3 * (ceiling (width d R J) + bulkCost (width d R J))

lemma siteSize_nonneg (d R : ℕ) (J : ℝ) : 0 ≤ siteSize d R J :=
  mul_nonneg (by norm_num) (add_nonneg (ceiling_nonneg _) (bulkCost_nonneg _))

lemma site_norm (h : G.mat = Gibbs.total Λ V) (k : RangeOn Λ V R)
    (g : Incident Λ V J) (j : 0 ≤ J) (x : Λ) :
    ‖site G x‖ ≤ siteSize d R J :=
  sum_axis fun a => (GramLine.uniform (seed_decay h k g j (x,a))
    (width_pos d R j) (onsite_hermitian _ _) 0).trans
      (le_add_of_nonneg_right (bulkCost_nonneg _))

lemma site_close (m : Movement d R J U) (y : 0 < U) (j : 0 ≤ J)
    (h : RangeOn M.sites M.D R) (g : Incident M.sites M.D J)
    (i : S ⊆ M.sites) (x : S) (k : hood M.sites {x.val} (n+R+R) ⊆ S) :
    ‖sites i (site (M.piece i) x) - site M.energy ⟨x.val,i x.property⟩‖ ≤
      siteSize d R J * U * exp (-radiusRate d R J*n) := by
  rw [site,site,map_sum,←sum_sub_distrib,siteSize,mul_assoc 3,mul_assoc 3,
    mul_assoc (_ + _)]
  apply sum_axis
  intro a
  have b := (m.restrict y j h g i x a k).bulk_bound 0
  rw [abs_zero,exp_zero,mul_one] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (ceiling_nonneg _)) (by positivity))

end Gibbs.JumpPatch
