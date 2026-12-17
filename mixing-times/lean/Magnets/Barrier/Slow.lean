import Magnets.Barrier.Band

/-!
# A local static criterion for exponentially slow exact CKG mixing

The constants require only common interaction bounds. The test support
may be an arbitrarily small part of a very large sample.
-/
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

private lemma absorb (C : ℝ) :
    ∃ u : ℝ, 1 ≤ u ∧ ∀ t ≥ u, exp t * (6 * factor * (C * exp t * (3 * exp (-6*t)))) <
      log 2 / 2 := by
  have p : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  refine ⟨max 1 (18*factor*C/(log 2 / 2)),le_max_left _ _,?_⟩
  intro t k
  have e : 18*factor*C/(log 2 / 2) < exp (4*t) := by
    linarith [(max_le_iff.mp k).1,(max_le_iff.mp k).2,add_one_le_exp (4*t)]
  rw [div_lt_iff₀ p] at e
  apply lt_of_mul_lt_mul_right _ (exp_nonneg (4*t))
  rw [mul_comm (log _ / _)]
  apply lt_of_eq_of_lt _ e
  calc
    _ = 18*factor*C*(exp t*exp t*exp (-6*t)*exp (4*t)) := by ring
    _ = _ := by rw [←exp_add,←exp_add,←exp_add,show t+t+ -6*t+4*t = 0 by ring,
      exp_zero,mul_one]

theorem slow (w : Bounds F R J) :
    ∃ a u : ℝ, 0 < a ∧ 1 ≤ u ∧ ∀ S ∈ F, ∀ {Q : Region d}, Q.Nonempty → Q ⊆ S.sites →
    ∀ U : Op S.Space, Supported Q U → ‖U‖ ≤ 1 →
    S.target.mean U = 0 → 1/2 ≤ (S.target.mean (Uᴴ * U)).re →
    ∀ t ≥ u, (Q.card:ℝ) ≤ exp t → Tests S U (exp (-a*t)) → Lower S (exp t) := by
  obtain ⟨a,h,j⟩ := band w
  obtain ⟨C,p,f⟩ := profile w
  obtain ⟨u,b,y⟩ := absorb C
  refine ⟨a,u,h,b,?_⟩
  intro S s Q q l U m n e v t z r k
  have g := f S s q l U m n _ (by positivity) (j S s U n t (b.trans z) k)
  exact lower e v (g.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    r p.le) (by positivity))) (exp_nonneg _) (y t z)

end Barrier
end Magnets
