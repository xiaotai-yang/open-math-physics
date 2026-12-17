import Magnets.Pressure.Agreement
import Magnets.Targets
import Gibbs.Tables.Core

/-!
# Logarithmic mixing for the planar unfrustrated Heisenberg family

The upper bound uses ordinary clustering and mean agreement directly.
There is no assumption of stability under arbitrary Hamiltonian perturbations.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {β : ℝ}

theorem planar_mlsi (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) : MLSI (unfrustrated 2 R β J) :=
  (Lee.Flow.boundary R p k).mlsi (unfrustrated_regular 2 R p k)

theorem planar_rapid (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) : Rapid (unfrustrated 2 R β J) :=
  (planar_mlsi R p k).rapid (unfrustrated_regular 2 R p k)

theorem planar_upper (R : ℕ) (p : 0 < β) (k : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ unfrustrated 2 R β J, Upper S (C*log (2+S.size)) :=
  logarithmic_upper (planar_rapid R p.le k.le)

/-- Row 1, uniformly over volumes and all allowed couplings. -/
theorem planar_heisenberg : PlanarHeisenberg := by
  intro R β J p k
  exact logarithmic (unfrustrated_regular 2 R p.le k.le) (planar_rapid R p.le k.le)

end Magnets
