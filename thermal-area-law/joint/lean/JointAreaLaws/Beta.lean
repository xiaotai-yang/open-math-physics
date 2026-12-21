import JointAreaLaws.Algebra
import Gibbs.Quantum.ProductEnergy

/-! Rescaling a Hamiltonian between physical and dimensionless units.
The construction works in both directions and preserves every term
after rescaling. The Gibbs matrix is the normalized exponential. -/
noncomputable section
namespace JointAreaLaws.Box
open Real Gibbs Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {D d R : ℕ} {β J b : ℝ} {Λ : Box D d}

namespace Local
variable (H : Λ.Local R J)

/-- Absorb the inverse temperature into all local terms. -/
def atBeta (hβ : 0 < β) : Λ.Local R (β*J) where
  E := Energy.ofHermitian ((β:ℂ) • H.E.mat) (H.E.hermitian.smul (by simp [IsSelfAdjoint]))
  term A := (β:ℂ) • H.term A
  total := by rw [Energy.ofHermitian_mat,H.total,Finset.smul_sum]
  hermitian A := (H.hermitian A).smul (by simp [IsSelfAdjoint])
  support A := (H.support A).smul _
  range A hn := H.range A (fun he => hn (by rw [he,smul_zero]))
  strength x := by
    simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hβ.le,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H.strength x) hβ.le

variable (hβ : 0 < β)

theorem scaled_energy : (H.atBeta hβ).E.mat = (β:ℂ) • H.E.mat :=
  Energy.ofHermitian_mat _ _

theorem partition_function : ((H.atBeta hβ).E.Z:ℂ) =
    trace (NormedSpace.exp ((-(β:ℂ)) • H.E.mat)) := by
  rw [← Energy.partition_mat,H.scaled_energy,Gibbs.partition,neg_smul]

theorem gibbs_matrix : (H.atBeta hβ).σ.mat =
    ((H.atBeta hβ).E.Z:ℂ)⁻¹ • NormedSpace.exp ((-(β:ℂ)) • H.E.mat) := by
  rw [neg_smul,← H.scaled_energy hβ,← Energy.boltzmann,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (H.atBeta hβ).E.Z_pos.ne')]

end Local

def Local.withBound (H : Λ.Local R b) (h : b ≤ J) : Λ.Local R J :=
  ⟨H.E,H.term,H.total,H.hermitian,H.support,H.range,fun x => (H.strength x).trans h⟩

theorem Local.physical (H : Λ.Local R (β*J)) (hβ : 0 < β) :
    ∃ G : Λ.Local R J,(G.atBeta hβ).σ.mat = H.σ.mat ∧
      ∀ Z,(G.atBeta hβ).term Z = H.term Z := by
  let G := (H.atBeta (inv_pos.mpr hβ)).withBound
    (show β⁻¹*(β*J) ≤ J by rw [inv_mul_cancel_left₀ hβ.ne'])
  have ht (Z) : (G.atBeta hβ).term Z = H.term Z := by
    change (β:ℂ) • ((↑β⁻¹:ℂ) • H.term Z) = _
    rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  exact ⟨G,Energy.gibbs_congr (by rw [(G.atBeta hβ).total,H.total];simp only [ht]),ht⟩

end JointAreaLaws.Box
