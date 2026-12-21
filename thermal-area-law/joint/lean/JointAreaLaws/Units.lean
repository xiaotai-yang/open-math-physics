import JointAreaLaws.Endpoints
import JointAreaLaws.DynamicalLaw
import JointAreaLaws.Input.AllTimes

/-!
Dictionary between arbitrary local input matrices in physical units and
the dimensionless energies used in the proofs. The existence of a
spectral frame follows from Hermiticity in finite dimension.
-/
noncomputable section
namespace JointAreaLaws
open Real Gibbs Matrix Finset
open scoped Matrix.Norms.L2Operator
set_option maxRecDepth 4096

namespace Box
variable {D d R : ℕ} {J β : ℝ} {Λ : Box D d}

/-- Start with exactly one local matrix per finite support, as in (2). -/
def fromTerms (h : ∀ A : Λ.Region,Op (Λ.Basis A))
    (ha : ∀ A,(h A).IsHermitian)
    (hr : ∀ A,h A ≠ 0 → Λ.InRange A R)
    (hc : ∀ x,∑ A : Λ.Region with x ∈ A,‖h A‖ ≤ J) : Λ.Local R J where
  E := Energy.ofHermitian _ (Field.sum_h univ (fun A => Λ.alg A (h A))
    (fun A => embed_hermitian _ (ha A)))
  term A := Λ.alg A (h A)
  total := Energy.ofHermitian_mat _ _
  hermitian A := embed_hermitian _ (ha A)
  support A := ⟨h A,rfl⟩
  range A hn := hr A (fun he => hn (by rw [he,map_zero]))
  strength x := by simp only [alg_norm];exact hc x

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

theorem clock (t : ℝ) (P : Op Λ.Config) : (H.atBeta hβ).evolve (t/β) P = H.evolve t P := by
  have hn := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [evolve,evolve,H.scaled_energy,smul_smul,smul_smul,Complex.ofReal_div,
    mul_right_comm _ Complex.I,div_mul_cancel₀ _ hn,mul_right_comm _ Complex.I,
    neg_mul,div_mul_cancel₀ _ hn]

theorem physical_excess (ρ : State Λ.Config) :
    ρ.entropy (H.atBeta hβ).σ =
      β * (ρ.mean H.E.mat - (H.atBeta hβ).σ.mean H.E.mat).re - S ρ + S (H.atBeta hβ).σ := by
  rw [(H.atBeta hβ).excess,H.scaled_energy]
  simp only [State.mean,Matrix.mul_smul,trace_smul,smul_eq_mul,← mul_sub,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end Local
end Box

theorem physical_time {β : ℝ} (hβ : 0 < β) (J t : ℝ) : β * J * |t/β| = J*|t| := by
  rw [abs_div,abs_of_pos hβ];field_simp

theorem bounded_time {β : ℝ} (hβ : 0 < β) (t c : ℝ) : |t/β| ≤ c ↔ |t| ≤ c*β := by
  rw [abs_div,abs_of_pos hβ,div_le_iff₀ hβ]

theorem physical_scale {β : ℝ} (hβ : 0 < β) (J t : ℝ) :
    timeScale (β*J) (t/β) = √(1+β*J) + J*|t|/√(1+β*J) := by
  rw [timeScale,physical_time hβ]

theorem input_scale {β J : ℝ} {d R : ℕ} {Λ : Box 1 d}
    (H : Λ.Local R J) (hβ : 0 < β) (Z : Λ.Region) :
    ((↑(β*J):ℂ)⁻¹ • (H.atBeta hβ).term Z) = (J:ℂ)⁻¹ • H.term Z := by
  change _ • ((β:ℂ) • H.term Z) = _
  rw [Complex.ofReal_mul,_root_.mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ.ne'),mul_one]

end JointAreaLaws
