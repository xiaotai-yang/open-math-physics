import Magnets.Barrier.Far

/-! # Interpolate the local error with a summable spatial bound -/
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

def Quiet (S : Sample d) (U : Op S.Space) (ε : ℝ) :=
  ∀ (i : S.sites) (j : Axis),
    Gradient S.energy (onsite S.sites (i,j)) U (S.target.eval sqrt) ε

theorem profile (h : Bounds F R J) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ F, ∀ {Q : Region d}, Q.Nonempty → Q ⊆ S.sites →
    ∀ U : Op S.Space, Supported Q U → ‖U‖ ≤ 1 →
    ∀ ε : ℝ, 0 ≤ ε → Quiet S U ε → Budget S S.target U (C * Q.card * ε) := by
  obtain ⟨L,a,l,p,g⟩ := far h
  obtain ⟨M,m,q⟩ := decay_sum d p
  refine ⟨L*M,by positivity,?_⟩
  intro S s Q hQ sub U k b ε e y
  let f (i : Site d) := L * Gibbs.decay a hQ i
  have n (i) : 0 ≤ f i := mul_nonneg l.le (exp_nonneg _)
  refine ⟨fun i => min ε (f i), ?_, ?_⟩
  · intro i j t
    rw [min_mul_of_nonneg _ _ (exp_nonneg _)]
    exact le_min (y i j t) (g S s hQ sub U k b i j t)
  apply (sum_le_sum (s:=S.sites) fun i _ =>
    (sq (min ε (f i))).le.trans (mul_le_mul (min_le_right _ _) (min_le_left _ _)
      (le_min e (n i)) (n i))).trans
  unfold f
  rw [←Finset.sum_mul,←Finset.mul_sum, mul_assoc L M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q hQ _) l.le) e

end Barrier
end Magnets
