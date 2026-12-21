import ThermalSeparability.HighTemperature
import ThermalSeparability.Separable.Minimum

/-!
# The physical Hamiltonian and the Gibbs state

The input is one Hermitian operator per support, in the full product
basis. A spectral frame is constructed automatically. Multiplication by
β takes place before invoking the dimensionless local-energy lemmas.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {D d R r k : ℕ} {Λ : Box D d} {β J b : ℝ} {A C G : Λ.Region}

structure Interaction (Λ : Box D d) where
  term : Λ.Region → Op Λ.Config
  hermitian : ∀ Z, (term Z).IsHermitian
  support : ∀ Z, Λ.Supported Z (term Z)

namespace Interaction

variable (H : Interaction Λ)

def strength (J : ℝ) :=
  ∀ x : Λ.Point, ∑ Z : Λ.Region with x ∈ Z, ‖H.term Z‖ ≤ J

def finiteRange (R : ℕ) := ∀ Z, H.term Z ≠ 0 → Λ.InRange Z R
def supportSize (k : ℕ) := ∀ Z, H.term Z ≠ 0 → Z.card ≤ k

def energy := ∑ Z, H.term Z

theorem energy_hermitian : H.energy.IsHermitian := by
  rw [energy,IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun Z _ => (H.hermitian Z).eq

def spectral (β : ℝ) := Energy.ofHermitian ((β:ℂ) • H.energy)
  (H.energy_hermitian.smul (show IsSelfAdjoint (β:ℂ) by simp [IsSelfAdjoint]))

def thermal (β : ℝ) := (H.spectral β).gibbs

theorem matrix (β : ℝ) :
    (H.thermal β).mat =
      (trace (NormedSpace.exp (-((β:ℂ) • H.energy))))⁻¹ •
        NormedSpace.exp (-((β:ℂ) • H.energy)) := by
  have e : NormedSpace.exp (-((β:ℂ) • H.energy)) =
      (↑(H.spectral β).Z:ℂ) • (H.thermal β).mat := by
    rw [thermal,Energy.boltzmann,spectral,Energy.ofHermitian_mat]
  rw [e,trace_smul,State.trace_mat,smul_eq_mul,mul_one,smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (H.spectral β).Z_pos.ne'),one_smul]

theorem strength_nonneg (h : H.strength J) : 0 ≤ J :=
  (sum_nonneg fun _ _ => norm_nonneg _).trans (h (fun _ => 0))

theorem scaled_strength (hs : H.strength J) (hb : 0 ≤ β*J) (x : Λ.Point) :
    ∑ Z : Λ.Region with x ∈ Z, ‖(β:ℂ) • H.term Z‖ ≤ β*J := by
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs x) (abs_nonneg _)).trans_eq
  conv_lhs => rhs;rw [←abs_of_nonneg (H.strength_nonneg hs)]
  rw [←abs_mul,abs_of_nonneg hb]

def scaled (hR : H.finiteRange R) (hs : H.strength J) (hb : 0 ≤ β*J) :
    Λ.Local R (β*J) where
  E := H.spectral β
  term Z := (β:ℂ) • H.term Z
  total := by rw [spectral,Energy.ofHermitian_mat,energy,Finset.smul_sum]
  hermitian Z := (H.hermitian Z).smul (show IsSelfAdjoint (β:ℂ) by simp [IsSelfAdjoint])
  support Z := (H.support Z).smul _
  range Z h := hR Z (by intro e;rw [e,smul_zero] at h;exact h rfl)
  strength := H.scaled_strength hs hb

theorem scaled_thermal (hR : H.finiteRange R) (hs : H.strength J) (hb : 0 ≤ β*J) :
    (H.scaled hR hs hb).σ = H.thermal β := rfl

theorem some_range : ∃ R, H.finiteRange R := by
  let w := fun p : Λ.Point × Λ.Point => Λ.distance p.1 p.2
  refine ⟨univ.sup w,fun _ _ x _ y _ => ?_⟩
  exact Finset.le_sup (f:=w) (mem_univ (x,y))

theorem few (hR : H.finiteRange R) (hs : H.strength J) (hb : 0 ≤ β*J)
    (hk : H.supportSize k) : Hot.Few (H.scaled hR hs hb) k := by
  intro Z h
  apply hk
  intro e
  apply h
  change (β:ℂ) • H.term Z = 0
  rw [e,smul_zero]

/-- Theorem 5 with no interaction range in the hypotheses. -/
theorem fully_separable (hs : H.strength J) (hb : 0 ≤ β*J)
    (hk : 1 ≤ k) (h : H.supportSize k) (ht : 4*k*(4*(d:ℝ))^k*(β*J) ≤ 1) :
    FullySeparable Λ (H.thermal β) := by
  obtain ⟨R,hR⟩ := H.some_range
  exact high_temperature (H.scaled hR hs hb) hb hk (H.few hR hs hb h) ht

end Interaction
end ThermalSeparability
