import Magnets.Barrier.Profile
import Magnets.Barrier.Near
import Gibbs.Rows.Budget

/-! # A bandwidth linear in the required exponent suffices -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {x y : Site d}

open CkgGap Gibbs.Deflection
namespace Barrier
variable {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] {D : Energy μ} {A B P : Op μ}
  {b c v w ε T a C : ℝ} {F : Family d} {Q : Region d} {U : Op S.Space}

def Tests (S : Sample d) (U : Op S.Space) (ε : ℝ) :=
  size S.energy (brack S.energy.mat U) ≤ ε ∧
  ∀ (i : S.sites) (j : Axis), size S.energy (brack U (onsite S.sites (i,j))) ≤ ε

theorem band (w : Bounds F R J) :
    ∃ a : ℝ, 0 < a ∧ ∀ S ∈ F, ∀ U : Op S.Space, ‖U‖ ≤ 1 →
    ∀ t : ℝ, 1 ≤ t → Tests S U (exp (-a*t)) → Quiet S U (3*exp (-6*t)) := by
  let r := Rows.width d R J
  have p : 0 < r := Rows.width_pos d R w.nonneg
  let v := Rows.speed r 4
  have q : 0 ≤ v := (Rows.speed_pos p (by norm_num)).le
  have i := Rows.costRate_pos q
  refine ⟨Rows.costRate v+5,by positivity,?_⟩
  intro S m U b t e k j l u
  have z : 0 ≤ v*t := mul_nonneg q (zero_le_one.trans e)
  have h := Rows.cut_close p z (Rows.seed_decay S.energy_mat (w.range S m)
    (w.incident S m) w.nonneg (j,l))
  apply (near b (onsite_norm _ _) k.1 (k.2 j l) z h u).trans
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  have y : Rows.single (v*t) ≤ exp ((Rows.costRate v-1)*t) :=
    (le_mul_of_one_le_left (zero_le_two.trans (Rows.single_ge z)) one_le_two).trans
      (Rows.single_rate q e)
  apply (add_le_add (mul_le_mul_of_nonneg_right y (exp_nonneg _))
    (mul_le_mul_of_nonneg_left (Rows.error_bound p (show (0:ℝ) ≤ 4 by norm_num) e)
      zero_le_two)).trans_eq
  rw [←exp_add,Gibbs.Copy.rate]
  ring_nf

end Barrier
end Magnets
