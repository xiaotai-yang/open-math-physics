import LocalExpectations.Measurement
import Gibbs.Reference.MatrixAnalysis
import LocalExpectations.BiasBound
import Gibbs.Quantum.Columns
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The two thermal forms and the jumps

This file proves Eqs. (8), (9), (10) and (45), Eq. (48) for the jumps, and Lemma 7 of *Classical estimation of
local observables in two-dimensional quantum Gibbs states*, for any finite system. `D` is the energy (with the
inverse temperature included), `ρ` is its Gibbs state, `S = √ρ`, and the jumps `P k` are `N` Hermitian
matrices with square one. The generator on observables is `-𝒢`, and `𝒬_t = e^{-t𝒢}`. Eq. (11) is in
`BiasBound`.

There are two natural ways to measure a matrix in the state `ρ`. The generator is self-adjoint for the form
`(X, Y)_s = Tr (S X S Y)`, and `(F, 𝒢 F)_s` bounds how fast the overlap `(F, 𝒬_t F)_s` changes in time. The
norm `‖X‖_g = ‖X S‖₂` is the one in which commutators with local matrices are easy to bound. Lemma 7 says that
the first rate is controlled by commutators in the second norm.

* `gaussAmp` and `metroRate` are the functions `φ` and `γ` of Eq. (8), and `jumpAt D P v` is `A_{P,v}`.
* `theta D X = S⁻¹ X S`, `gibbsNorm D X = ‖X S‖₂`, and `jumpForm D P X` is the form `ℰ(X)` of Eq. (46).
* `FilterBound D B η` states the two bounds (48) for a family of matrices `B v`. `FilterBound.integral_mul_le`
  and `FilterBound.integral_mul_theta_le` are the forms in which they are used.
* `generator_eq`, `lossTerm_add`, `lossTerm_balance`, `lossTerm_unique`: the generator of the Gibbs library is
  the one of Eq. (9), and the two equations there determine `B`.
* `theta_jumpAt`, `metroRate_reflect`: Eq. (10). `filterBound_jumpAt`: Eq. (48) for the jumps, with `η = 1`.
* `jumpForm_eq`: `ℰ(X) = Re Tr (ρ X 𝒢 X)`. `jumpForm_le`: `ℰ(X) ≤ 2 N ‖X‖_g²`.
* `one_sub_overlap_flow_le`: Eq. (45). `neg_overlap_generator_le`: Lemma 7, with the constants `2` and `4 N`.
* `Measurement.one_sub_overlap_le`: both together for `F = ∑ f(z) M_z`, as used in the comparison (16).

**Idea of the proof of Lemma 7.** Let `G₀` multiply the entry `i j` in the energy basis by
`cosh ((E i - E j)/2) ≥ 1`. For Hermitian `X` this gives `‖X‖_g² = (X, G₀ X)_s` and `ℰ(X) = (G₀ X, 𝒢 X)_s`. So
along the path `F_u = e^{-u G₀} F` the form `(F_u, 𝒢 F_u)_s` has the derivative `-2 ℰ(F_u)`, and it tends to
zero. Split `F_u` into `e^{-u} F` and a remainder. The first part gives `2 ℰ(F)`. The remainder vanishes for
`G₀ = 1`, and `ℰ(X) ≤ 2 N ‖X‖_g²` bounds its contribution by the difference of the two norms of `F`. The paper
integrates over `u`. Here an explicit function of `u` is shown to be monotone, without improper integrals.
-/

noncomputable section
open Matrix Finset MeasureTheory CkgGap Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

namespace LocalExpectations

/-! ### Definitions -/

section Definitions

/-- The Gaussian `φ(v) = (2π)^(-1/4) e^(-v²/4)` of Eq. (8). -/
def gaussAmp (v : ℝ) : ℝ := (√(√(2 * Real.pi)))⁻¹ * Real.exp (-v ^ 2 / 4)

/-- The rate `γ(v) = e^(-max (v + 1/2, 0))` of Eq. (8). -/
def metroRate (v : ℝ) : ℝ := Real.exp (-max (v + 1 / 2) 0)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Eq. (8).** The filtered jump `A_{P,v} = ∑ ν, φ(v - ν) P_ν`. In the energy basis the entry `i j` of `P`,
with Bohr frequency `ν = E i - E j`, is multiplied by `φ(v - ν)`. -/
def jumpAt (D : Gibbs.Energy ι) (P : Gibbs.Op ι) (v : ℝ) : Gibbs.Op ι :=
  D.fromBasis (Matrix.of fun i j => (gaussAmp (v - (D.E i - D.E j)) : ℂ) * D.toBasis P i j)

variable [Nonempty ι]

/-- The conjugation `θ(X) = S⁻¹ X S` with `S = √ρ`. -/
def theta (D : Gibbs.Energy ι) (X : Gibbs.Op ι) : Gibbs.Op ι := (gibbsRoot D)⁻¹ * X * gibbsRoot D

/-- The norm `‖X‖_g = ‖X S‖₂`, with the Hilbert–Schmidt norm `‖·‖₂`. -/
def gibbsNorm (D : Gibbs.Energy ι) (X : Gibbs.Op ι) : ℝ := CkgGap.matHsNorm (X * gibbsRoot D)

/-- **Eq. (46).** The form `ℰ(X) = ½ ∑ P, ∫ γ(v) ‖[A_{P,v}, X]‖_g² dv` for the jumps `P k`. -/
def jumpForm (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) (X : Gibbs.Op ι) : ℝ :=
  1 / 2 * ∑ k, ∫ v, metroRate v * gibbsNorm D (jumpAt D (P k) v * X - X * jumpAt D (P k) v) ^ 2

/-- **Eq. (48).** Both norms of the family `B` are at most `η`: the integrals of `γ(v) B_v† B_v` and of
`γ(v) θ(B_v) θ(B_v)†` over `v` converge, and their operator norms are at most `η²`. -/
structure FilterBound (D : Gibbs.Energy ι) (B : ℝ → Gibbs.Op ι) (η : ℝ) : Prop where
  integrable_left : Integrable fun v => (metroRate v : ℂ) • ((B v)ᴴ * B v)
  integrable_right : Integrable fun v => (metroRate v : ℂ) • (theta D (B v) * (theta D (B v))ᴴ)
  left_le : ‖∫ v, (metroRate v : ℂ) • ((B v)ᴴ * B v)‖ ≤ η ^ 2
  right_le : ‖∫ v, (metroRate v : ℂ) • (theta D (B v) * (theta D (B v))ᴴ)‖ ≤ η ^ 2

end Definitions

section Coordinates
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### The square root in the energy basis -/

section Root
variable [Nonempty ι] (D : Gibbs.Energy ι)

/-- The eigenvalues of `S = √ρ`. -/
def sv (i : ι) : ℝ := √(D.gibbs.p i)

theorem sv_pos (i : ι) : 0 < sv D i := Real.sqrt_pos.mpr (D.faithful i)

theorem sv_ne (i : ι) : (sv D i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sv_pos D i).ne'

theorem sv_sq (i : ι) : sv D i * sv D i = D.gibbs.p i := Real.mul_self_sqrt (D.faithful i).le

theorem sv_ratio (i j : ι) : sv D j = Real.exp ((D.E i - D.E j) / 2) * sv D i := by
  have h : ∀ i, sv D i = Real.exp (-D.E i / 2) / √D.Z := by
    intro i
    rw [sv, Gibbs.Energy.gibbs, Real.sqrt_div (Real.exp_pos _).le, ← Real.exp_half]
  rw [h, h, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

theorem root_eq : gibbsRoot D = D.fromBasis (diagonal fun i => (sv D i : ℂ)) := rfl

@[simp] theorem root_basis : D.toBasis (gibbsRoot D) = diagonal fun i => (sv D i : ℂ) := by
  rw [root_eq, D.to_from]

@[simp] theorem mat_basis : D.toBasis D.gibbs.mat = diagonal fun i => (D.gibbs.p i : ℂ) := by
  change D.toBasis (D.fromBasis _) = _
  rw [D.to_from]
  rfl

theorem mat_hermitian : D.gibbs.matᴴ = D.gibbs.mat := D.gibbs.psd.isHermitian

theorem root_mul_inv : gibbsRoot D * (gibbsRoot D)⁻¹ = 1 := by
  rw [Matrix.inv_eq_right_inv (BiasBound.root_mul_inv D), BiasBound.root_mul_inv]

end Root

/-! ### The scalar functions -/

theorem gaussAmp_pos (v : ℝ) : 0 < gaussAmp v := by unfold gaussAmp; positivity

theorem metroRate_pos (v : ℝ) : 0 < metroRate v := Real.exp_pos _

theorem metroRate_le_one (v : ℝ) : metroRate v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))

theorem continuous_gaussAmp : Continuous gaussAmp := by unfold gaussAmp; fun_prop

theorem continuous_metroRate : Continuous metroRate := by unfold metroRate; fun_prop

theorem gaussAmp_reflect (v ν : ℝ) :
    Real.exp (ν / 2) * gaussAmp (v - ν) = Real.exp (v / 2 + 1 / 4) * gaussAmp (-1 - v + ν) := by
  unfold gaussAmp
  rw [mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp (v / 2 + 1 / 4)), ← Real.exp_add]
  congr 2
  ring

end ThermalForms
open ThermalForms

/-- `S θ(X) = X S`. -/
theorem root_mul_theta [Nonempty ι] (D : Gibbs.Energy ι) (X : Gibbs.Op ι) :
    gibbsRoot D * theta D X = X * gibbsRoot D := by
  rw [theta, ← Matrix.mul_assoc, ← Matrix.mul_assoc, root_mul_inv, Matrix.one_mul]

/-- **Eq. (10)**, the second identity: `γ(v) e^(v + 1/2) = γ(-1 - v)`. -/
theorem metroRate_reflect (v : ℝ) : metroRate v * Real.exp (v + 1 / 2) = metroRate (-1 - v) := by
  unfold metroRate
  rw [← Real.exp_add]
  congr 1
  rcases le_total 0 (v + 1 / 2) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

namespace ThermalForms

/-- `θ` multiplies the entry `i j` by `e^((E i - E j)/2)`. -/
theorem theta_basis [Nonempty ι] (D : Gibbs.Energy ι) (X : Gibbs.Op ι) (i j : ι) :
    D.toBasis (theta D X) i j = (Real.exp ((D.E i - D.E j) / 2) : ℂ) * D.toBasis X i j := by
  have h := congrArg (fun A => D.toBasis A i j) (root_mul_theta D X)
  simp only [D.toBasis_mul, root_basis, diagonal_mul, mul_diagonal] at h
  refine mul_left_cancel₀ (sv_ne D i) ?_
  rw [h, sv_ratio D i j, Complex.ofReal_mul]
  ring

theorem jumpAt_basis (D : Gibbs.Energy ι) (P : Gibbs.Op ι) (v : ℝ) (i j : ι) :
    D.toBasis (jumpAt D P v) i j = (gaussAmp (v - (D.E i - D.E j)) : ℂ) * D.toBasis P i j := by
  rw [jumpAt, D.to_from, of_apply]

end ThermalForms

/-- The Bohr frequencies, the differences of two energies. -/
def bohrFreq (D : Gibbs.Energy ι) : Finset ℝ := univ.image fun x : ι × ι => D.E x.1 - D.E x.2

/-- The part `P_ν` of `P` with the Bohr frequency `ν`. -/
def bohrPart (D : Gibbs.Energy ι) (P : Gibbs.Op ι) (ν : ℝ) : Gibbs.Op ι :=
  D.fromBasis (Matrix.of fun i j => if D.E i - D.E j = ν then D.toBasis P i j else 0)

/-- The defining property of the parts in Eq. (8): `[K, P_ν] = ν P_ν`. -/
theorem commutator_bohrPart (D : Gibbs.Energy ι) (P : Gibbs.Op ι) (ν : ℝ) :
    D.mat * bohrPart D P ν - bohrPart D P ν * D.mat = (ν : ℂ) • bohrPart D P ν := by
  apply D.toBasis_injective
  ext i j
  have h : D.toBasis D.mat = diagonal fun i => (D.E i : ℂ) := D.to_from _
  rw [D.toBasis_sub, D.toBasis_mul, D.toBasis_mul, D.toBasis_smul, h, bohrPart, D.to_from, Matrix.sub_apply,
    diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs with hν
  · rw [← hν]
    push_cast
    ring
  · ring

/-- **Eq. (8).** `A_{P,v} = ∑ ν, φ(v - ν) P_ν`, a sum over the Bohr frequencies. -/
theorem jumpAt_eq_sum (D : Gibbs.Energy ι) (P : Gibbs.Op ι) (v : ℝ) :
    jumpAt D P v = ∑ ν ∈ bohrFreq D, (gaussAmp (v - ν) : ℂ) • bohrPart D P ν := by
  apply D.toBasis_injective
  ext i j
  have h : D.toBasis (∑ ν ∈ bohrFreq D, (gaussAmp (v - ν) : ℂ) • bohrPart D P ν) =
      ∑ ν ∈ bohrFreq D, (gaussAmp (v - ν) : ℂ) • D.toBasis (bohrPart D P ν) := by
    simp only [Gibbs.Energy.toBasis, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hm : D.E i - D.E j ∈ bohrFreq D :=
    mem_image_of_mem (fun x : ι × ι => D.E x.1 - D.E x.2) (mem_univ (i, j))
  rw [h, jumpAt_basis, Matrix.sum_apply]
  simp only [bohrPart, D.to_from, Matrix.smul_apply, of_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hm]

variable [Nonempty ι]

/-- **Eq. (10)**, the first identity: `θ(A_{P,v}) = e^(v/2 + 1/4) A†_{P,-1-v}` for a Hermitian jump `P`. -/
theorem theta_jumpAt (D : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : P.IsHermitian) (v : ℝ) :
    theta D (jumpAt D P v) = (Real.exp (v / 2 + 1 / 4) : ℂ) • (jumpAt D P (-1 - v))ᴴ := by
  apply D.toBasis_injective
  ext i j
  rw [theta_basis, jumpAt_basis, D.toBasis_smul, D.toBasis_star, Matrix.smul_apply, conjTranspose_apply,
    jumpAt_basis, StarMul.star_mul, (D.toBasis_hermitian hP).apply i j, smul_eq_mul, ← mul_assoc,
    mul_comm (D.toBasis P i j), ← mul_assoc]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    gaussAmp_reflect v (D.E i - D.E j)]
  congr 3
  ring

end Coordinates

section Generator
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### Integrals of matrices, entry by entry in the energy basis -/

section Integrals
variable (D : Gibbs.Energy ι)

/-- The entry `i j` in the energy basis, as a linear functional. -/
def entryL (i j : ι) : Gibbs.Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => D.toBasis A i j
      map_add' := fun A B => by rw [D.toBasis_add, Matrix.add_apply]
      map_smul' := fun z A => by rw [D.toBasis_smul, Matrix.smul_apply, RingHom.id_apply] }

theorem entryL_apply (i j : ι) (A : Gibbs.Op ι) : entryL D i j A = D.toBasis A i j := rfl

theorem basis_ext {A B : Gibbs.Op ι} (h : ∀ i j, D.toBasis A i j = D.toBasis B i j) : A = B :=
  D.toBasis_injective (Matrix.ext h)

theorem integral_basis {f : ℝ → Gibbs.Op ι} (hf : Integrable f) (i j : ι) :
    D.toBasis (∫ v, f v) i j = ∫ v, D.toBasis (f v) i j :=
  ((entryL D i j).integral_comp_comm hf).symm

theorem expand_basis (A : Gibbs.Op ι) :
    A = ∑ x : ι × ι, D.toBasis A x.1 x.2 • D.fromBasis (Matrix.single x.1 x.2 1) := by
  apply D.toBasis_injective
  rw [D.toBasis_sum]
  simp only [D.toBasis_smul, D.to_from]
  rw [Fintype.sum_prod_type]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_and, sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem integrable_of_basis {f : ℝ → Gibbs.Op ι} (h : ∀ i j, Integrable fun v => D.toBasis (f v) i j) :
    Integrable f := by
  have e : f = fun v => ∑ x : ι × ι, D.toBasis (f v) x.1 x.2 • D.fromBasis (Matrix.single x.1 x.2 1) :=
    funext fun v => expand_basis D (f v)
  rw [e]
  exact integrable_finset_sum _ fun x _ => (h x.1 x.2).smul_const _

theorem continuous_of_basis {f : ℝ → Gibbs.Op ι} (h : ∀ i j, Continuous fun v => D.toBasis (f v) i j) :
    Continuous f := by
  have e : f = fun v => ∑ x : ι × ι, D.toBasis (f v) x.1 x.2 • D.fromBasis (Matrix.single x.1 x.2 1) :=
    funext fun v => expand_basis D (f v)
  rw [e]
  exact continuous_finset_sum _ fun x _ => (h x.1 x.2).smul continuous_const

theorem continuous_jumpAt (P : Gibbs.Op ι) : Continuous (jumpAt D P) := by
  refine continuous_of_basis D fun i j => ?_
  simp only [jumpAt_basis]
  exact (Complex.continuous_ofReal.comp (continuous_gaussAmp.comp (by fun_prop))).mul continuous_const

/-! ### The gain of Eq. (9) -/

theorem integrand_eq (ν μ v : ℝ) :
    Gibbs.CKG.integrand ν μ v = metroRate v * (gaussAmp (v - ν) * gaussAmp (v - μ)) := by
  unfold Gibbs.CKG.integrand Gibbs.CKG.amplitude metroRate gaussAmp
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The integrand `γ(v) A†_{P,v} X A_{P,v}` of Eq. (9). -/
def sandwich (P X : Gibbs.Op ι) (v : ℝ) : Gibbs.Op ι :=
  (metroRate v : ℂ) • ((jumpAt D P v)ᴴ * X * jumpAt D P v)

theorem sandwich_basis (P X : Gibbs.Op ι) (v : ℝ) (j l : ι) :
    D.toBasis (sandwich D P X v) j l = ∑ x : ι × ι,
      (Gibbs.CKG.integrand (D.E x.1 - D.E j) (D.E x.2 - D.E l) v : ℂ) *
        ((star (D.toBasis P x.1 j) * D.toBasis P x.2 l) * D.toBasis X x.1 x.2) := by
  rw [sandwich, D.toBasis_smul, D.toBasis_mul, D.toBasis_mul, D.toBasis_star, Matrix.smul_apply,
    Gibbs.CKG.sandwich_entry, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [jumpAt_basis, jumpAt_basis, integrand_eq, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem integrable_sandwich (P X : Gibbs.Op ι) : Integrable (sandwich D P X) := by
  refine integrable_of_basis D fun j l => ?_
  simp only [sandwich_basis]
  exact integrable_finset_sum _ fun x _ => (Gibbs.CKG.integrand_integrable _ _).ofReal.mul_const _

theorem integral_sandwich (P X : Gibbs.Op ι) :
    D.toBasis (∫ v, sandwich D P X v) = Gibbs.CKG.gain D.E (D.toBasis P) (D.toBasis X) := by
  ext j l
  rw [integral_basis D (integrable_sandwich D P X)]
  simp only [sandwich_basis]
  rw [integral_finset_sum _ fun x _ => (Gibbs.CKG.integrand_integrable _ _).ofReal.mul_const _,
    Gibbs.CKG.gain_apply]
  refine sum_congr rfl fun x _ => ?_
  have h : ∫ v, (Gibbs.CKG.integrand (D.E x.1 - D.E j) (D.E x.2 - D.E l) v : ℂ) =
      (Gibbs.CKG.coeff (D.E x.1 - D.E j) (D.E x.2 - D.E l) : ℂ) := integral_ofReal
  calc _ = (∫ v, (Gibbs.CKG.integrand (D.E x.1 - D.E j) (D.E x.2 - D.E l) v : ℂ)) *
        ((star (D.toBasis P x.1 j) * D.toBasis P x.2 l) * D.toBasis X x.1 x.2) :=
        integral_mul_const (μ := volume) _ fun v : ℝ =>
          (Gibbs.CKG.integrand (D.E x.1 - D.E j) (D.E x.2 - D.E l) v : ℂ)
    _ = _ := by rw [h, Gibbs.CKG.entry]; ring

end Integrals
end ThermalForms
open ThermalForms

/-- The matrix `B` of Eq. (9). -/
def lossTerm (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) : Gibbs.Op ι :=
  ∑ k, D.fromBasis (Gibbs.CKG.drift D.E (D.toBasis (P k)))

/-- **Eq. (9).** The generator `-𝒢` on observables, as an integral over the filtered jumps. -/
theorem generator_eq (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) (X : Gibbs.Op ι) :
    Gibbs.CKG.generator D P X =
      (∑ k, ∫ v, (metroRate v : ℂ) • ((jumpAt D (P k) v)ᴴ * X * jumpAt D (P k) v)) -
        (lossTerm D P)ᴴ * X - X * lossTerm D P := by
  change _ = (∑ k, ∫ v, sandwich D (P k) X v) - _ - _
  apply D.toBasis_injective
  simp only [Gibbs.CKG.generator_apply, D.toBasis_sum, D.toBasis_sub, D.toBasis_mul, D.toBasis_star,
    Gibbs.CKG.single_basis, Gibbs.CKG.seed_apply, integral_sandwich, lossTerm, D.to_from,
    conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, sum_sub_distrib]

/-- **Eq. (9)**, the first equation for `B`: `B + B† = ∑ P, ∫ γ(v) A†_{P,v} A_{P,v} dv`. -/
theorem lossTerm_add (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) :
    lossTerm D P + (lossTerm D P)ᴴ =
      ∑ k, ∫ v, (metroRate v : ℂ) • ((jumpAt D (P k) v)ᴴ * jumpAt D (P k) v) := by
  have e : ∀ k, (∫ v, (metroRate v : ℂ) • ((jumpAt D (P k) v)ᴴ * jumpAt D (P k) v)) =
      ∫ v, sandwich D (P k) 1 v := by
    intro k
    simp only [sandwich, Matrix.mul_one]
  simp only [e]
  apply D.toBasis_injective
  simp only [D.toBasis_add, D.toBasis_star, lossTerm, D.toBasis_sum, D.to_from, conjTranspose_sum,
    ← sum_add_distrib, Gibbs.CKG.drift_mass, integral_sandwich, D.toBasis_one, Gibbs.CKG.mass]

variable [Nonempty ι]

/-- **Eq. (9)**, the second equation for `B`: `B S = S B†`. -/
theorem lossTerm_balance (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) :
    lossTerm D P * gibbsRoot D = gibbsRoot D * (lossTerm D P)ᴴ := by
  have hS : (diagonal fun i => (sv D i : ℂ)) = ((√D.Z)⁻¹ : ℂ) • Gibbs.CKG.W D.E := by
    rw [Gibbs.CKG.W, ← diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Gibbs.CKG.w, sv, Gibbs.Energy.gibbs, Real.sqrt_div (Real.exp_pos _).le,
      ← Real.exp_half, Complex.ofReal_div, div_eq_inv_mul]
  apply D.toBasis_injective
  simp only [D.toBasis_mul, D.toBasis_star, root_basis, lossTerm, D.toBasis_sum, D.to_from,
    conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, hS, Matrix.mul_smul, Matrix.smul_mul,
    Gibbs.CKG.drift_balance]

/-- The two equations for `B` in Eq. (9) determine `B`. -/
theorem lossTerm_unique (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) {B : Gibbs.Op ι}
    (h₁ : B + Bᴴ = ∑ k, ∫ v, (metroRate v : ℂ) • ((jumpAt D (P k) v)ᴴ * jumpAt D (P k) v))
    (h₂ : B * gibbsRoot D = gibbsRoot D * Bᴴ) : B = lossTerm D P := by
  rw [← lossTerm_add] at h₁
  have h₃ := lossTerm_balance D P
  refine basis_ext D fun i j => ?_
  have e₁ := congrArg (fun A => D.toBasis A i j) h₁
  have e₂ := congrArg (fun A => D.toBasis A i j) h₂
  have e₃ := congrArg (fun A => D.toBasis A i j) h₃
  simp only [D.toBasis_add, D.toBasis_mul, root_basis, mul_diagonal, diagonal_mul, Matrix.add_apply]
    at e₁ e₂ e₃
  have hs : (sv D i : ℂ) + sv D j ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (sv_pos D i) (sv_pos D j)).ne'
  refine mul_right_cancel₀ hs ?_
  linear_combination (sv D i : ℂ) * e₁ + e₂ - e₃

end Generator

section Plancherel
open scoped MatrixOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### From a bound on an integral of Gram matrices to Hilbert–Schmidt norms -/

omit [DecidableEq ι] in
theorem hs_real_smul_mul {m : Type*} [Fintype m] (r : ℝ) (C : Gibbs.Op ι) (Y : Matrix ι m ℂ) :
    r * matHsNormSq (C * Y) = (trace (Yᴴ * ((r : ℂ) • (Cᴴ * C)) * Y)).re := by
  rw [matHsNormSq, matInner, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  simp only [Matrix.mul_assoc]

/-- The functional `Z ↦ Re Tr (Y† Z Y)`. -/
def quadL {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) : Gibbs.Op ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => (trace (Yᴴ * Z * Y)).re
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
      map_smul' := fun r A => by
        rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply]
        exact Complex.smul_re r _ }

omit [DecidableEq ι] in
theorem quadL_apply [DecidableEq ι] {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) (Z : Gibbs.Op ι) :
    quadL Y Z = (trace (Yᴴ * Z * Y)).re := rfl

theorem quadL_le {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) (Z : Gibbs.Op ι) :
    quadL Y Z ≤ ‖Z‖ * matHsNormSq Y := by
  classical
  rw [quadL_apply, Matrix.mul_assoc, ← matHsNorm_sq]
  refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_hsNorm _ _).trans ?_)
  rw [matHsNorm_conjTranspose]
  have h := mul_le_mul_of_nonneg_left (matHsNorm_mul_le_opNorm_mul_hsNorm Z Y) (matHsNorm_nonneg Y)
  refine h.trans_eq ?_
  change matHsNorm Y * (‖Z‖ * matHsNorm Y) = _
  ring

theorem integrable_gram {C : ℝ → Gibbs.Op ι} (h : Integrable fun v => (metroRate v : ℂ) • ((C v)ᴴ * C v))
    {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) :
    Integrable fun v => metroRate v * matHsNormSq (C v * Y) := by
  simp only [hs_real_smul_mul, ← quadL_apply]
  exact (quadL Y).integrable_comp h

theorem integral_gram_le {C : ℝ → Gibbs.Op ι} (h : Integrable fun v => (metroRate v : ℂ) • ((C v)ᴴ * C v))
    {c : ℝ} (hc : ‖∫ v, (metroRate v : ℂ) • ((C v)ᴴ * C v)‖ ≤ c)
    {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) :
    ∫ v, metroRate v * matHsNormSq (C v * Y) ≤ c * matHsNormSq Y := by
  simp only [hs_real_smul_mul, ← quadL_apply]
  rw [(quadL Y).integral_comp_comm h]
  exact (quadL_le Y _).trans (mul_le_mul_of_nonneg_right hc (matHsNormSq_nonneg Y))

theorem hsSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHsNormSq Aᴴ = matHsNormSq A := by
  rw [← matHsNorm_sq, matHsNorm_conjTranspose, matHsNorm_sq]

end ThermalForms
open ThermalForms

section FilterBound
variable [Nonempty ι] {D : Gibbs.Energy ι} {B : ℝ → Gibbs.Op ι} {η : ℝ} (h : FilterBound D B η)
include h

theorem FilterBound.integrable_mul {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) :
    Integrable fun v => metroRate v * matHsNormSq (B v * Y) := integrable_gram h.integrable_left Y

/-- The first bound of Eq. (48), in the form in which it is used. -/
theorem FilterBound.integral_mul_le {m : Type*} [Fintype m] (Y : Matrix ι m ℂ) :
    ∫ v, metroRate v * matHsNormSq (B v * Y) ≤ η ^ 2 * matHsNormSq Y :=
  integral_gram_le h.integrable_left h.left_le Y

theorem FilterBound.integrable_mul_theta {m : Type*} [Fintype m] (Y : Matrix m ι ℂ) :
    Integrable fun v => metroRate v * matHsNormSq (Y * theta D (B v)) := by
  have h1 : Integrable fun v => (metroRate v : ℂ) • (((theta D (B v))ᴴ)ᴴ * (theta D (B v))ᴴ) := by
    simpa only [conjTranspose_conjTranspose] using h.integrable_right
  refine (integrable_gram h1 Yᴴ).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [← conjTranspose_mul, hsSq_conjTranspose]

/-- The second bound of Eq. (48), in the form in which it is used. -/
theorem FilterBound.integral_mul_theta_le {m : Type*} [Fintype m] (Y : Matrix m ι ℂ) :
    ∫ v, metroRate v * matHsNormSq (Y * theta D (B v)) ≤ η ^ 2 * matHsNormSq Y := by
  have h1 : Integrable fun v => (metroRate v : ℂ) • (((theta D (B v))ᴴ)ᴴ * (theta D (B v))ᴴ) := by
    simpa only [conjTranspose_conjTranspose] using h.integrable_right
  have h2 : ‖∫ v, (metroRate v : ℂ) • (((theta D (B v))ᴴ)ᴴ * (theta D (B v))ᴴ)‖ ≤ η ^ 2 := by
    simpa only [conjTranspose_conjTranspose] using h.right_le
  have h3 := integral_gram_le h1 h2 Yᴴ
  simp only [← conjTranspose_mul, hsSq_conjTranspose] at h3
  exact h3

end FilterBound

namespace ThermalForms

/-! ### Plancherel for the filtered jumps -/

/-- The overlap `∫ φ(v - ν) φ(v - μ) dv = e^(-(ν - μ)²/8)`. -/
def gaussOverlap (ν μ : ℝ) : ℝ := Real.exp (-(ν - μ) ^ 2 / 8)

theorem gauss_mul (ν μ v : ℝ) : gaussAmp (v - ν) * gaussAmp (v - μ) =
    (gaussOverlap ν μ * (√(2 * Real.pi))⁻¹) * Real.exp (-(1 / 2) * (v - (ν + μ) / 2) ^ 2) := by
  unfold gaussAmp gaussOverlap
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_add,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_gauss_mul (ν μ : ℝ) : Integrable fun v => gaussAmp (v - ν) * gaussAmp (v - μ) := by
  simp_rw [gauss_mul]
  exact ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).comp_sub_right
    ((ν + μ) / 2)).const_mul _

theorem integral_gauss_mul (ν μ : ℝ) : ∫ v, gaussAmp (v - ν) * gaussAmp (v - μ) = gaussOverlap ν μ := by
  simp_rw [gauss_mul]
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2)),
    integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

/-- The rejected part of the filter is a Gram kernel as well. -/
theorem rejected_gram : Gibbs.CKG.GramFormula (fun ν μ => gaussOverlap ν μ - Gibbs.CKG.coeff ν μ)
    (fun v ν => √(1 - metroRate v) * gaussAmp (v - ν)) := by
  have e : ∀ ν μ, Gibbs.CKG.feature (fun v ν => √(1 - metroRate v) * gaussAmp (v - ν)) ν μ =
      fun v => gaussAmp (v - ν) * gaussAmp (v - μ) - Gibbs.CKG.integrand ν μ v := by
    intro ν μ
    funext v
    rw [Gibbs.CKG.feature, integrand_eq, mul_mul_mul_comm,
      Real.mul_self_sqrt (sub_nonneg.mpr (metroRate_le_one v))]
    ring
  refine ⟨fun ν μ => ?_, fun ν μ => ?_⟩
  · rw [e]
    exact (integrable_gauss_mul ν μ).sub (Gibbs.CKG.integrand_integrable ν μ)
  · rw [e, integral_sub (integrable_gauss_mul ν μ) (Gibbs.CKG.integrand_integrable ν μ), integral_gauss_mul]
    rfl

variable (D : Gibbs.Energy ι)

theorem posSemidef_of_basis {A : Gibbs.Op ι} (h : (D.toBasis A).PosSemidef) : A.PosSemidef := by
  rw [← D.from_to A]
  exact h.mul_mul_conjTranspose_same D.U

theorem sandwich_one_psd (P : Gibbs.Op ι) : (∫ v, sandwich D P 1 v).PosSemidef := by
  apply posSemidef_of_basis D
  rw [integral_sandwich, D.toBasis_one]
  exact Gibbs.CKG.gain_psd _ _ _ PosSemidef.one

theorem one_sub_sandwich_psd {P : Gibbs.Op ι} (hP : Pᴴ * P = 1) :
    (1 - ∫ v, sandwich D P 1 v).PosSemidef := by
  apply posSemidef_of_basis D
  have hb : (D.toBasis P)ᴴ * D.toBasis P = 1 := by
    rw [← D.toBasis_star, ← D.toBasis_mul, hP, D.toBasis_one]
  have e : D.toBasis (1 - ∫ v, sandwich D P 1 v) = ∑ i, (diagonal (D.toBasis P i))ᴴ *
      Gibbs.CKG.gram (fun ν μ => gaussOverlap ν μ - Gibbs.CKG.coeff ν μ) (fun j => D.E i - D.E j) *
        diagonal (D.toBasis P i) := by
    rw [D.toBasis_sub, integral_sandwich, D.toBasis_one]
    ext j l
    have h1 : (1 : Gibbs.Op ι) j l = ∑ i, (gaussOverlap (D.E i - D.E j) (D.E i - D.E l) : ℂ) *
        (star (D.toBasis P i j) * D.toBasis P i l) := by
      have h2 : ∀ i, gaussOverlap (D.E i - D.E j) (D.E i - D.E l) = Real.exp (-(D.E l - D.E j) ^ 2 / 8) := by
        intro i
        unfold gaussOverlap
        congr 3
        ring
      simp only [h2]
      rw [← Finset.mul_sum]
      have h3 := congrArg (fun A : Gibbs.Op ι => A j l) hb
      simp only [Matrix.mul_apply, conjTranspose_apply] at h3
      rw [h3]
      by_cases hjl : j = l
      · subst hjl
        simp
      · rw [Matrix.one_apply_ne hjl, mul_zero]
    rw [Matrix.sub_apply, h1, Gibbs.CKG.gain_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Matrix.one_apply_ne (Ne.symm hk), mul_zero])
      (fun hh => absurd (Finset.mem_univ i) hh), Matrix.one_apply_eq, mul_one, Gibbs.CKG.entry,
      mul_diagonal, diagonal_conjTranspose, diagonal_mul, Gibbs.CKG.gram, of_apply]
    push_cast
    rw [Pi.star_apply]
    ring
  rw [e]
  exact posSemidef_sum _ fun i _ => (rejected_gram.psd _).conjTranspose_mul_mul_same _

theorem norm_sandwich_one_le [Nonempty ι] {P : Gibbs.Op ι} (hP : Pᴴ * P = 1) :
    ‖∫ v, sandwich D P 1 v‖ ≤ 1 :=
  (Gibbs.psd_norm_mono (sandwich_one_psd D P) (one_sub_sandwich_psd D hP)).trans_eq CStarRing.norm_one

end ThermalForms

variable [Nonempty ι]

namespace ThermalForms

omit [Nonempty ι] in
theorem left_eq_sandwich (D : Gibbs.Energy ι) (P : Gibbs.Op ι) (v : ℝ) :
    (metroRate v : ℂ) • ((jumpAt D P v)ᴴ * jumpAt D P v) = sandwich D P 1 v := by
  rw [sandwich, Matrix.mul_one]

/-- By Eq. (10) the second integrand in Eq. (48) is the reflection of the first one. -/
theorem right_eq_sandwich (D : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : P.IsHermitian) (v : ℝ) :
    (metroRate v : ℂ) • (theta D (jumpAt D P v) * (theta D (jumpAt D P v))ᴴ) = sandwich D P 1 (-1 - v) := by
  rw [theta_jumpAt D hP, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, sandwich, Matrix.mul_one, ← metroRate_reflect, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
  congr 3
  ring

theorem integral_right (D : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : P.IsHermitian) :
    ∫ v, (metroRate v : ℂ) • (theta D (jumpAt D P v) * (theta D (jumpAt D P v))ᴴ) =
      ∫ v, sandwich D P 1 v := by
  simp only [right_eq_sandwich D hP]
  exact integral_sub_left_eq_self (fun v => sandwich D P 1 v) volume (-1)

end ThermalForms

/-- **Eq. (48) for the jumps.** For a Hermitian jump with `P² = 1` both bounds hold with `η = 1`. -/
theorem filterBound_jumpAt (D : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : P.IsHermitian) (hP2 : P * P = 1) :
    FilterBound D (jumpAt D P) 1 := by
  have hP' : Pᴴ * P = 1 := by rw [hP.eq, hP2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [left_eq_sandwich]
    exact integrable_sandwich D P 1
  · simp only [right_eq_sandwich D hP]
    exact (integrable_sandwich D P 1).comp_sub_left (-1)
  · simp only [left_eq_sandwich, one_pow]
    exact norm_sandwich_one_le D hP'
  · rw [integral_right D hP, one_pow]
    exact norm_sandwich_one_le D hP'

/-- `∫ γ(v) A†_{P,v} A_{P,v} dv ≤ 1` and `∫ γ(v) θ(A_{P,v}) θ(A_{P,v})† dv ≤ 1` in the order of matrices. -/
theorem one_sub_integral_jumpAt_posSemidef (D : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : P.IsHermitian)
    (hP2 : P * P = 1) :
    (1 - ∫ v, (metroRate v : ℂ) • ((jumpAt D P v)ᴴ * jumpAt D P v)).PosSemidef ∧
      (1 - ∫ v, (metroRate v : ℂ) • (theta D (jumpAt D P v) * (theta D (jumpAt D P v))ᴴ)).PosSemidef := by
  have hP' : Pᴴ * P = 1 := by rw [hP.eq, hP2]
  rw [integral_right D hP]
  simp only [left_eq_sandwich]
  exact ⟨one_sub_sandwich_psd D hP', one_sub_sandwich_psd D hP'⟩

end Plancherel

section Commutators
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### Commutators in the norm `‖·‖_g` -/

theorem hsSq_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    matHsNormSq (A + B) ≤ 2 * matHsNormSq A + 2 * matHsNormSq B := by
  simp only [matHsNormSq_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := norm_add_le (A i j) (B i j)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem hsSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHsNormSq (-A) = matHsNormSq A := by simp [matHsNormSq_eq_sum]

theorem hsSq_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    matHsNormSq (A - B) ≤ 2 * matHsNormSq A + 2 * matHsNormSq B := by
  rw [sub_eq_add_neg, ← hsSq_neg B]
  exact hsSq_add_le A (-B)

theorem hsSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℂ) :
    matHsNormSq ((c : ℂ) • A) = c ^ 2 * matHsNormSq A := by
  simp only [matHsNormSq_eq_sum, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

section Norm
variable [Nonempty ι] (D : Gibbs.Energy ι)

theorem gibbsNorm_sq (X : Gibbs.Op ι) : gibbsNorm D X ^ 2 = matHsNormSq (X * gibbsRoot D) :=
  matHsNorm_sq _

theorem comm_root (A X : Gibbs.Op ι) : (A * X - X * A) * gibbsRoot D =
    A * (X * gibbsRoot D) - X * gibbsRoot D * theta D A := by
  rw [Matrix.sub_mul, Matrix.mul_assoc X (gibbsRoot D), root_mul_theta, Matrix.mul_assoc, Matrix.mul_assoc]

theorem commSq_le (A X : Gibbs.Op ι) : gibbsNorm D (A * X - X * A) ^ 2 ≤
    2 * matHsNormSq (A * (X * gibbsRoot D)) + 2 * matHsNormSq (X * gibbsRoot D * theta D A) := by
  rw [gibbsNorm_sq, comm_root]
  exact hsSq_sub_le _ _

theorem continuous_hsSq {m n : Type*} [Fintype m] [Fintype n] :
    Continuous fun A : Matrix m n ℂ => matHsNormSq A := by
  unfold matHsNormSq matInner
  exact Complex.continuous_re.comp
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace)

end Norm
end ThermalForms
open ThermalForms

variable [Nonempty ι]

/-- The commutators of a continuous family with the bounds (48) are square integrable. -/
theorem FilterBound.integrable_comm {D : Gibbs.Energy ι} {B : ℝ → Gibbs.Op ι} {η : ℝ}
    (h : FilterBound D B η) (hB : Continuous B) (X : Gibbs.Op ι) :
    Integrable fun v => metroRate v * gibbsNorm D (B v * X - X * B v) ^ 2 := by
  have h1 := ((h.integrable_mul (X * gibbsRoot D)).const_mul 2).add
    ((h.integrable_mul_theta (X * gibbsRoot D)).const_mul 2)
  have hc : Continuous fun v => metroRate v * gibbsNorm D (B v * X - X * B v) ^ 2 := by
    simp only [gibbsNorm_sq]
    exact continuous_metroRate.mul (continuous_hsSq.comp
      (((hB.mul continuous_const).sub (continuous_const.mul hB)).mul continuous_const))
  refine h1.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (metroRate_pos v).le (sq_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (commSq_le D (B v) X) (metroRate_pos v).le).trans_eq ?_
  simp only [Pi.add_apply]
  ring

/-- The two bounds (48) control the commutators: `∫ γ(v) ‖[B_v, X]‖_g² dv ≤ 4 η² ‖X‖_g²`. -/
theorem FilterBound.integral_comm_le {D : Gibbs.Energy ι} {B : ℝ → Gibbs.Op ι} {η : ℝ}
    (h : FilterBound D B η) (hB : Continuous B) (X : Gibbs.Op ι) :
    ∫ v, metroRate v * gibbsNorm D (B v * X - X * B v) ^ 2 ≤ 4 * η ^ 2 * gibbsNorm D X ^ 2 := by
  have i1 := (h.integrable_mul (X * gibbsRoot D)).const_mul 2
  have i2 := (h.integrable_mul_theta (X * gibbsRoot D)).const_mul 2
  calc ∫ v, metroRate v * gibbsNorm D (B v * X - X * B v) ^ 2
      ≤ ∫ v, (2 * (metroRate v * matHsNormSq (B v * (X * gibbsRoot D))) +
          2 * (metroRate v * matHsNormSq (X * gibbsRoot D * theta D (B v)))) := by
        refine integral_mono (h.integrable_comm hB X) (i1.add i2) fun v => ?_
        refine (mul_le_mul_of_nonneg_left (commSq_le D (B v) X) (metroRate_pos v).le).trans_eq ?_
        ring
    _ = 2 * (∫ v, metroRate v * matHsNormSq (B v * (X * gibbsRoot D))) +
          2 * ∫ v, metroRate v * matHsNormSq (X * gibbsRoot D * theta D (B v)) := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * (η ^ 2 * matHsNormSq (X * gibbsRoot D)) + 2 * (η ^ 2 * matHsNormSq (X * gibbsRoot D)) :=
        add_le_add (mul_le_mul_of_nonneg_left (h.integral_mul_le _) (by norm_num))
          (mul_le_mul_of_nonneg_left (h.integral_mul_theta_le _) (by norm_num))
    _ = _ := by rw [gibbsNorm_sq]; ring

section Form
variable (D : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian) (hP2 : ∀ k, P k * P k = 1)

theorem jumpForm_nonneg (P : κ → Gibbs.Op ι) (X : Gibbs.Op ι) : 0 ≤ jumpForm D P X :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    integral_nonneg fun v => mul_nonneg (metroRate_pos v).le (sq_nonneg _))

include hP hP2

omit [Fintype κ] in
theorem integrable_jumpForm (X : Gibbs.Op ι) (k : κ) :
    Integrable fun v => metroRate v * gibbsNorm D (jumpAt D (P k) v * X - X * jumpAt D (P k) v) ^ 2 :=
  (filterBound_jumpAt D (hP k) (hP2 k)).integrable_comm (continuous_jumpAt D (P k)) X

/-- `ℰ(X) ≤ 2 N ‖X‖_g²` for `N` jumps. -/
theorem jumpForm_le (X : Gibbs.Op ι) :
    jumpForm D P X ≤ 2 * Fintype.card κ * gibbsNorm D X ^ 2 := by
  have h : ∀ k, ∫ v, metroRate v * gibbsNorm D (jumpAt D (P k) v * X - X * jumpAt D (P k) v) ^ 2 ≤
      4 * gibbsNorm D X ^ 2 := by
    intro k
    have := (filterBound_jumpAt D (hP k) (hP2 k)).integral_comm_le (continuous_jumpAt D (P k)) X
    rwa [one_pow, mul_one] at this
  calc jumpForm D P X ≤ 1 / 2 * ∑ _k : κ, 4 * gibbsNorm D X ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h k) (by norm_num)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem jumpForm_add_le (X Y : Gibbs.Op ι) :
    jumpForm D P (X + Y) ≤ 2 * jumpForm D P X + 2 * jumpForm D P Y := by
  have h : ∀ k, ∫ v, metroRate v * gibbsNorm D (jumpAt D (P k) v * (X + Y) - (X + Y) * jumpAt D (P k) v) ^ 2 ≤
      2 * (∫ v, metroRate v * gibbsNorm D (jumpAt D (P k) v * X - X * jumpAt D (P k) v) ^ 2) +
      2 * ∫ v, metroRate v * gibbsNorm D (jumpAt D (P k) v * Y - Y * jumpAt D (P k) v) ^ 2 := by
    intro k
    have iX := (integrable_jumpForm D hP hP2 X k).const_mul 2
    have iY := (integrable_jumpForm D hP hP2 Y k).const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add iX iY]
    refine integral_mono (integrable_jumpForm D hP hP2 (X + Y) k) (iX.add iY) fun v => ?_
    have e : (jumpAt D (P k) v * (X + Y) - (X + Y) * jumpAt D (P k) v) * gibbsRoot D =
        (jumpAt D (P k) v * X - X * jumpAt D (P k) v) * gibbsRoot D +
        (jumpAt D (P k) v * Y - Y * jumpAt D (P k) v) * gibbsRoot D := by
      rw [← Matrix.add_mul]
      congr 1
      rw [Matrix.mul_add, Matrix.add_mul]
      abel
    have h1 := mul_le_mul_of_nonneg_left (hsSq_add_le
      ((jumpAt D (P k) v * X - X * jumpAt D (P k) v) * gibbsRoot D)
      ((jumpAt D (P k) v * Y - Y * jumpAt D (P k) v) * gibbsRoot D)) (metroRate_pos v).le
    simp only [gibbsNorm_sq]
    rw [e]
    refine h1.trans_eq ?_
    ring
  have h2 := sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => h k
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  unfold jumpForm
  linarith

omit hP hP2 in
theorem jumpForm_smul (P : κ → Gibbs.Op ι) (c : ℝ) (X : Gibbs.Op ι) :
    jumpForm D P ((c : ℂ) • X) = c ^ 2 * jumpForm D P X := by
  have h : ∀ k v, metroRate v * gibbsNorm D (jumpAt D (P k) v * ((c : ℂ) • X) -
      ((c : ℂ) • X) * jumpAt D (P k) v) ^ 2 =
      c ^ 2 * (metroRate v * gibbsNorm D (jumpAt D (P k) v * X - X * jumpAt D (P k) v) ^ 2) := by
    intro k v
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, gibbsNorm_sq, gibbsNorm_sq, Matrix.smul_mul, hsSq_smul]
    ring
  unfold jumpForm
  simp only [h, integral_const_mul, ← Finset.mul_sum]
  ring

end Form

end Commutators

section EnergyForm
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### The jumps and the energy form -/

/-- The generator commutes with the adjoint. -/
theorem generator_star (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) (X : Gibbs.Op ι) :
    (Gibbs.CKG.generator D P X)ᴴ = Gibbs.CKG.generator D P Xᴴ := by
  rw [Gibbs.CKG.generator_apply, Gibbs.CKG.generator_apply, conjTranspose_sum]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨B, F, h⟩ := Gibbs.CKG.single_kraus D (P k)
  rw [h, h, conjTranspose_sub, conjTranspose_sub, conjTranspose_sum, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, sub_right_comm]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun n _ => ?_) rfl) rfl
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem generator_hermitian (D : Gibbs.Energy ι) (P : κ → Gibbs.Op ι) {X : Gibbs.Op ι}
    (hX : X.IsHermitian) : (Gibbs.CKG.generator D P X).IsHermitian := by
  rw [IsHermitian, generator_star, hX.eq]

variable [Nonempty ι] (D : Gibbs.Energy ι)

/-- The functional `Z ↦ Re Tr (ρ A Z B)`. -/
def sideL (A B : Gibbs.Op ι) : Gibbs.Op ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => (trace (D.gibbs.mat * (A * Z * B))).re
      map_add' := fun Z W => by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
      map_smul' := fun r Z => by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, RingHom.id_apply]
        exact Complex.smul_re r _ }

theorem sideL_apply (A B Z : Gibbs.Op ι) :
    sideL D A B Z = (trace (D.gibbs.mat * (A * Z * B))).re := rfl

theorem hs_root_eq (M : Gibbs.Op ι) :
    matHsNormSq (M * gibbsRoot D) = (trace (D.gibbs.mat * (Mᴴ * M))).re := by
  rw [matHsNormSq, matInner, conjTranspose_mul, (BiasBound.root_isHermitian D).eq,
    trace_mul_comm D.gibbs.mat, ← BiasBound.root_mul_root, Matrix.mul_assoc (gibbsRoot D),
    trace_mul_comm (gibbsRoot D)]
  simp only [Matrix.mul_assoc]

/-- The square of a commutator, before the integration over `v`. -/
theorem comm_expand (P : Gibbs.Op ι) {X : Gibbs.Op ι} (hX : X.IsHermitian) (v : ℝ) :
    metroRate v * gibbsNorm D (jumpAt D P v * X - X * jumpAt D P v) ^ 2 =
      sideL D X X (sandwich D P 1 v) - sideL D X 1 (sandwich D P X v) - sideL D 1 X (sandwich D P X v) +
        sideL D 1 1 (sandwich D P (X * X) v) := by
  set A := jumpAt D P v with hA
  have e : (A * X - X * A)ᴴ * (A * X - X * A) =
      X * (Aᴴ * 1 * A) * X - X * (Aᴴ * X * A) * 1 - 1 * (Aᴴ * X * A) * X + 1 * (Aᴴ * (X * X) * A) * 1 := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.eq]
    noncomm_ring
  have h : ∀ L R Y : Gibbs.Op ι, sideL D L R (sandwich D P Y v) =
      metroRate v * (trace (D.gibbs.mat * (L * (Aᴴ * Y * A) * R))).re := by
    intro L R Y
    rw [sideL_apply, sandwich, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [gibbsNorm_sq, hs_root_eq, e, h, h, h, h]
  simp only [Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

theorem integral_comm_expand (P : Gibbs.Op ι) {X : Gibbs.Op ι} (hX : X.IsHermitian) :
    ∫ v, metroRate v * gibbsNorm D (jumpAt D P v * X - X * jumpAt D P v) ^ 2 =
      sideL D X X (∫ v, sandwich D P 1 v) - sideL D X 1 (∫ v, sandwich D P X v) -
        sideL D 1 X (∫ v, sandwich D P X v) + sideL D 1 1 (∫ v, sandwich D P (X * X) v) := by
  simp only [comm_expand D P hX]
  have i : ∀ L R Y : Gibbs.Op ι, Integrable fun v => sideL D L R (sandwich D P Y v) := fun L R Y =>
    (sideL D L R).integrable_comp (integrable_sandwich D P Y)
  have c : ∀ L R Y : Gibbs.Op ι, ∫ v, sideL D L R (sandwich D P Y v) =
      sideL D L R (∫ v, sandwich D P Y v) := fun L R Y =>
    (sideL D L R).integral_comp_comm (integrable_sandwich D P Y)
  have a1 := i X X 1
  have a2 := i X 1 X
  have a3 := i 1 X X
  have a4 := i 1 1 (X * X)
  rw [← c X X 1, ← c X 1 X, ← c 1 X X, ← c 1 1 (X * X)]
  exact (integral_add ((a1.sub a2).sub a3) a4).trans (congrArg₂ _
    ((integral_sub (a1.sub a2) a3).trans (congrArg₂ _ (integral_sub a1 a2) rfl)) rfl)

omit [Nonempty ι] in
/-- The gain in terms of the generator. -/
theorem gain_eq (P : κ → Gibbs.Op ι) (Y : Gibbs.Op ι) :
    ∑ k, ∫ v, sandwich D (P k) Y v =
      Gibbs.CKG.generator D P Y + (lossTerm D P)ᴴ * Y + Y * lossTerm D P := by
  rw [generator_eq]
  change _ = (∑ k, ∫ v, sandwich D (P k) Y v) - _ - _ + _ + _
  abel

theorem trace_swap {X Y : Gibbs.Op ι} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (trace (D.gibbs.mat * (Y * X))).re = (trace (D.gibbs.mat * (X * Y))).re := by
  have h : (D.gibbs.mat * (Y * X))ᴴ = X * Y * D.gibbs.mat := by
    rw [conjTranspose_mul, conjTranspose_mul, hX.eq, hY.eq, mat_hermitian]
  rw [trace_mul_comm D.gibbs.mat (X * Y), ← h, trace_conjTranspose, Complex.star_def, Complex.conj_re]

end ThermalForms
open ThermalForms

variable [Nonempty ι]

/-- `ℰ(X) = Re Tr (ρ X 𝒢 X)` for Hermitian `X`, by stationarity of the Gibbs state. -/
theorem jumpForm_eq (D : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    {X : Gibbs.Op ι} (hX : X.IsHermitian) :
    jumpForm D P X = -(trace (D.gibbs.mat * (X * Gibbs.CKG.generator D P X))).re := by
  set L := Gibbs.CKG.generator D P with hL
  set B := lossTerm D P with hB
  have h1 : jumpForm D P X = 1 / 2 * (trace (D.gibbs.mat *
      (X * (∑ k, ∫ v, sandwich D (P k) 1 v) * X - X * (∑ k, ∫ v, sandwich D (P k) X v) * 1 -
        1 * (∑ k, ∫ v, sandwich D (P k) X v) * X + 1 * (∑ k, ∫ v, sandwich D (P k) (X * X) v) * 1))).re := by
    unfold jumpForm
    simp only [integral_comm_expand D _ hX, sum_add_distrib, sum_sub_distrib]
    rw [← map_sum, ← map_sum, ← map_sum, ← map_sum]
    simp only [sideL_apply, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Complex.add_re,
      Complex.sub_re]
  have h2 : X * (∑ k, ∫ v, sandwich D (P k) 1 v) * X - X * (∑ k, ∫ v, sandwich D (P k) X v) * 1 -
        1 * (∑ k, ∫ v, sandwich D (P k) X v) * X + 1 * (∑ k, ∫ v, sandwich D (P k) (X * X) v) * 1 =
      L (X * X) - X * L X - L X * X := by
    rw [gain_eq, gain_eq, gain_eq, Gibbs.CKG.unital, ← hL, ← hB]
    noncomm_ring
  have h3 : trace (D.gibbs.mat * L (X * X)) = 0 := Gibbs.CKG.stationary D P hP (X * X)
  rw [h1, h2, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, h3,
    Complex.zero_re, trace_swap D hX (generator_hermitian D P hX)]
  ring

end EnergyForm

section Time
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### The inner product of Eq. (11) and its change in time -/

section Pairing
variable [Nonempty ι] (D : Gibbs.Energy ι)

/-- The bilinear form `(X, Y)_s = Tr (S X S Y)` of Eq. (11). -/
def sform (X Y : Gibbs.Op ι) : ℂ := trace (gibbsRoot D * X * gibbsRoot D * Y)

theorem overlap_eq (Q : Gibbs.Generator ι) (F : Gibbs.Op ι) : overlap D Q F = (sform D F (Q F)).re := rfl

theorem sform_comm (X Y : Gibbs.Op ι) : sform D X Y = sform D Y X := by
  rw [sform, sform, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The generator is self-adjoint for `(·,·)_s`. -/
theorem sform_balance {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian) (X Y : Gibbs.Op ι) :
    sform D X (Gibbs.CKG.generator D P Y) = sform D (Gibbs.CKG.generator D P X) Y := by
  have h := BiasBound.generator_symm D hP Xᴴ Y
  rwa [generator_star, conjTranspose_conjTranspose] at h

/-- The real part of the form as a real linear functional of the second argument. -/
def sformR (X : Gibbs.Op ι) : Gibbs.Op ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (sform D X Y).re
      map_add' := fun Y Z => by rw [sform, Matrix.mul_add, trace_add, Complex.add_re]; rfl
      map_smul' := fun r Y => by
        rw [sform, Matrix.mul_smul, trace_smul]
        exact Complex.smul_re r _ }

theorem hasDerivAt_sform (X : Gibbs.Op ι) {Y : ℝ → Gibbs.Op ι} {Y' : Gibbs.Op ι} {t : ℝ}
    (h : HasDerivAt Y Y' t) : HasDerivAt (fun t => (sform D X (Y t)).re) (sform D X Y').re t :=
  (sformR D X).hasFDerivAt.comp_hasDerivAt t h

end Pairing

theorem hasDerivAt_evolution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (L : X →L[ℂ] X) (x : X) (t : ℝ) :
    HasDerivAt (fun t => Gibbs.evolution L t x) (Gibbs.evolution L t (L x)) t := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • L)) (NormedSpace.exp ((t : ℂ) • L) * L) (t : ℂ) :=
    hasDerivAt_exp_smul_const L (t : ℂ)
  have h2 := (ContinuousLinearMap.apply ℂ X x).hasFDerivAt.comp_hasDerivAt (t : ℂ) h1
  haveI : IsScalarTower ℝ ℂ X := ⟨fun r z y => by rw [Complex.real_smul, SemigroupAction.mul_smul]; rfl⟩
  have h3 := h2.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
  exact h3

theorem hasDerivAt_flow (L : Gibbs.Generator ι) (F : Gibbs.Op ι) (t : ℝ) :
    HasDerivAt (fun t => Gibbs.flow L t F) (Gibbs.flow L t (L F)) t :=
  hasDerivAt_evolution L F t

end ThermalForms
open ThermalForms

variable [Nonempty ι]

/-- **Eq. (45).** `1 - (F, 𝒬_t F)_s ≤ 1 - (F, F)_s + t (F, 𝒢 F)_s` for Hermitian `F` and `t ≥ 0`. The
generator is `-𝒢`, so the last form is the negative of its overlap. -/
theorem one_sub_overlap_flow_le (D : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    {F : Gibbs.Op ι} (hF : F.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    1 - overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) F ≤
      1 - overlap D 1 F + t * -overlap D (Gibbs.CKG.generator D P) F := by
  set L := Gibbs.CKG.generator D P with hL
  have hbal := sform_balance D hP
  -- the overlap and its first two derivatives
  have d1 : ∀ s, HasDerivAt (fun s => (sform D F (Gibbs.flow L s F)).re)
      (sform D F (Gibbs.flow L s (L F))).re s := fun s => hasDerivAt_sform D F (hasDerivAt_flow L F s)
  have d2 : ∀ s, HasDerivAt (fun s => (sform D F (Gibbs.flow L s (L F))).re)
      (sform D F (Gibbs.flow L s (L (L F)))).re s := fun s =>
    hasDerivAt_sform D F (hasDerivAt_flow L (L F) s)
  have hcomm : ∀ s X, Gibbs.flow L s (L X) = L (Gibbs.flow L s X) := fun s X =>
    (Gibbs.exp_intertwine L (L := (s : ℂ) • L) (M := (s : ℂ) • L) (fun x => by
      simp only [ContinuousLinearMap.smul_apply, map_smul]) X).symm
  -- the second derivative is `(Y, Y)_s` with `Y = 𝒬_{s/2} 𝒢 F`
  have hpos : ∀ s, 0 ≤ s → 0 ≤ (sform D F (Gibbs.flow L s (L (L F)))).re := by
    intro s hs
    have hQ := thermalMap_flow (D := D) hP (show 0 ≤ s / 2 by linarith)
    have e1 : Gibbs.flow L s (L F) = Gibbs.flow L (s / 2) (Gibbs.flow L (s / 2) (L F)) := by
      have h := congrArg (fun A : Gibbs.Generator ι => A (L F)) (Gibbs.flow_add L (s / 2) (s / 2))
      rwa [add_halves] at h
    have e : sform D F (Gibbs.flow L s (L (L F))) =
        sform D (Gibbs.flow L (s / 2) (L F)) (Gibbs.flow L (s / 2) (L F)) := by
      rw [hcomm, hbal, e1]
      exact hQ.symm _ _
    rw [e]
    exact BiasBound.form_self_nonneg (BiasBound.isHermitian_apply hQ (generator_hermitian D P hF))
  have hmono : MonotoneOn (fun s => (sform D F (Gibbs.flow L s (L F))).re) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (d2 s).continuousAt.continuousWithinAt)
      (fun s _ => (d2 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(d2 s).deriv]
    exact hpos s (le_of_lt hs)
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t)
    (fun s _ => (d1 s).continuousAt.continuousWithinAt)
    (fun s _ => (d1 s).differentiableAt.differentiableWithinAt)
    (C := (sform D F (Gibbs.flow L 0 (L F))).re) (fun s hs => by
      rw [(d1 s).deriv]
      rw [interior_Icc] at hs
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.1.le) hs.1.le) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
  rw [Gibbs.flow_zero, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, sub_zero] at h
  rw [overlap_eq, overlap_eq, overlap_eq, ContinuousLinearMap.one_apply]
  linarith

end Time

section Multipliers
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### Multipliers in the energy basis -/

section Schur
variable (D : Gibbs.Energy ι)

/-- Multiply the entry `x = (i, j)` in the energy basis by the real number `m x`. -/
def schur (m : ι × ι → ℝ) (F : Gibbs.Op ι) : Gibbs.Op ι :=
  D.fromBasis (Matrix.of fun i j => (m (i, j) : ℂ) * D.toBasis F i j)

theorem schur_basis (m : ι × ι → ℝ) (F : Gibbs.Op ι) (i j : ι) :
    D.toBasis (schur D m F) i j = (m (i, j) : ℂ) * D.toBasis F i j := by
  rw [schur, D.to_from, of_apply]

/-- One entry of `F` in the energy basis, as a matrix. -/
def piece (F : Gibbs.Op ι) (x : ι × ι) : Gibbs.Op ι :=
  D.toBasis F x.1 x.2 • D.fromBasis (Matrix.single x.1 x.2 1)

omit [Fintype ι] [DecidableEq ι] in
theorem real_smul_eq (r : ℝ) (A : Gibbs.Op ι) : r • A = (r : ℂ) • A := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem schur_eq_sum (m : ι × ι → ℝ) (F : Gibbs.Op ι) : schur D m F = ∑ x, m x • piece D F x := by
  rw [expand_basis D (schur D m F)]
  refine sum_congr rfl fun x _ => ?_
  rw [schur_basis, ← smul_smul, piece, real_smul_eq]

theorem map_real_smul (T : Gibbs.Generator ι) (r : ℝ) (A : Gibbs.Op ι) : T (r • A) = r • T A := by
  rw [real_smul_eq, real_smul_eq, map_smul]

theorem map_schur (T : Gibbs.Generator ι) (m : ι × ι → ℝ) (F : Gibbs.Op ι) :
    T (schur D m F) = ∑ x, m x • T (piece D F x) := by
  rw [schur_eq_sum, map_sum]
  exact sum_congr rfl fun x _ => map_real_smul T _ _

theorem hasDerivAt_map_schur (T : Gibbs.Generator ι) (F : Gibbs.Op ι) {m : ℝ → ι × ι → ℝ}
    {m' : ι × ι → ℝ} {u : ℝ} (h : ∀ x, HasDerivAt (fun u => m u x) (m' x) u) :
    HasDerivAt (fun u => T (schur D (m u) F)) (T (schur D m' F)) u := by
  simp only [map_schur]
  exact HasDerivAt.fun_sum fun x _ => (h x).smul_const (T (piece D F x))

theorem tendsto_map_schur (T : Gibbs.Generator ι) (F : Gibbs.Op ι) {m : ℝ → ι × ι → ℝ}
    (h : ∀ x, Tendsto (fun u => m u x) atTop (𝓝 0)) :
    Tendsto (fun u => T (schur D (m u) F)) atTop (𝓝 0) := by
  simp only [map_schur, real_smul_eq]
  have h1 := tendsto_finset_sum (univ : Finset (ι × ι)) fun x _ =>
    ((Complex.continuous_ofReal.tendsto 0).comp (h x)).smul_const (T (piece D F x))
  simpa only [Complex.ofReal_zero, zero_smul, sum_const_zero] using h1

theorem schur_hermitian {m : ι × ι → ℝ} (hm : ∀ i j, m (i, j) = m (j, i)) {F : Gibbs.Op ι}
    (hF : F.IsHermitian) : (schur D m F).IsHermitian := by
  apply D.toBasis_injective
  ext i j
  rw [D.toBasis_star, conjTranspose_apply, schur_basis, schur_basis, StarMul.star_mul,
    (D.toBasis_hermitian hF).apply i j, Complex.star_def, Complex.conj_ofReal, hm i j, mul_comm]

theorem schur_add (m₁ m₂ : ι × ι → ℝ) (F : Gibbs.Op ι) :
    schur D (fun x => m₁ x + m₂ x) F = schur D m₁ F + schur D m₂ F := by
  refine basis_ext D fun i j => ?_
  rw [D.toBasis_add, Matrix.add_apply, schur_basis, schur_basis, schur_basis, Complex.ofReal_add, add_mul]

theorem schur_const (r : ℝ) (F : Gibbs.Op ι) : schur D (fun _ => r) F = (r : ℂ) • F := by
  refine basis_ext D fun i j => ?_
  rw [schur_basis, D.toBasis_smul, Matrix.smul_apply, smul_eq_mul]

theorem schur_neg (m : ι × ι → ℝ) (F : Gibbs.Op ι) : schur D (fun x => -m x) F = -schur D m F := by
  have h : -schur D m F = (-1 : ℂ) • schur D m F := by rw [neg_one_smul]
  refine basis_ext D fun i j => ?_
  rw [h, D.toBasis_smul, Matrix.smul_apply, schur_basis, schur_basis, Complex.ofReal_neg, smul_eq_mul]
  ring

end Schur

/-! ### The two norms in the energy basis -/

section Norms
variable [Nonempty ι] (D : Gibbs.Energy ι)

/-- The eigenvalue `(p_i + p_j)/(2 √(p_i p_j)) = cosh ((E_i - E_j)/2)` of the multiplier `G₀` in the proof of
Lemma 7. -/
def cosw (x : ι × ι) : ℝ := Real.cosh ((D.E x.1 - D.E x.2) / 2)

omit [Nonempty ι] in
theorem one_le_cosw (x : ι × ι) : 1 ≤ cosw D x := Real.one_le_cosh _

omit [Nonempty ι] in
theorem cosw_swap (i j : ι) : cosw D (i, j) = cosw D (j, i) := by
  rw [cosw, cosw, ← Real.cosh_neg]
  congr 1
  ring

theorem sv_mul_cosw (i j : ι) :
    sv D i * sv D j * cosw D (i, j) = (D.gibbs.p i + D.gibbs.p j) / 2 := by
  have h1 := sv_ratio D i j
  have h2 := sv_ratio D j i
  rw [cosw, Real.cosh_eq, ← sv_sq D i, ← sv_sq D j]
  have h3 : Real.exp (-((D.E i - D.E j) / 2)) = Real.exp ((D.E j - D.E i) / 2) := by
    congr 1
    ring
  simp only [h3]
  linear_combination (-(sv D j) / 2) * h1 - (sv D i) / 2 * h2

/-- `(G₀ X, Y)_s = (Tr (ρ X Y) + Tr (ρ Y X))/2`. -/
theorem sform_cosw (X Y : Gibbs.Op ι) : sform D (schur D (cosw D) X) Y =
    (trace (D.gibbs.mat * (X * Y)) + trace (D.gibbs.mat * (Y * X))) / 2 := by
  have h1 : trace (D.gibbs.mat * (X * Y)) =
      ∑ i, ∑ j, (D.gibbs.p i : ℂ) * (D.toBasis X i j * D.toBasis Y j i) := by
    rw [← D.trace_toBasis, D.toBasis_mul, D.toBasis_mul, mat_basis, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  have h2 : trace (D.gibbs.mat * (Y * X)) =
      ∑ i, ∑ j, (D.gibbs.p j : ℂ) * (D.toBasis X i j * D.toBasis Y j i) := by
    rw [← D.trace_toBasis, D.toBasis_mul, D.toBasis_mul, mat_basis, Matrix.trace, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h3 : sform D (schur D (cosw D) X) Y =
      ∑ i, ∑ j, ((sv D i * sv D j * cosw D (i, j) : ℝ) : ℂ) * (D.toBasis X i j * D.toBasis Y j i) := by
    rw [sform, ← D.trace_toBasis]
    simp only [D.toBasis_mul, root_basis, Matrix.trace, Matrix.diag_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, diagonal_mul, schur_basis]
    push_cast
    ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sv_mul_cosw]
  push_cast
  ring

theorem gibbsNorm_basis (X : Gibbs.Op ι) :
    gibbsNorm D X ^ 2 = ∑ x : ι × ι, D.gibbs.p x.2 * ‖D.toBasis X x.1 x.2‖ ^ 2 := by
  rw [gibbsNorm_sq, hs_root_eq, ← D.trace_toBasis, D.toBasis_mul, D.toBasis_mul, D.toBasis_star, mat_basis,
    Matrix.trace, Complex.re_sum, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, Matrix.mul_apply, Complex.re_ofReal_mul, Complex.re_sum,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- `(F, F)_s` as a weighted sum with the weights of `‖F‖_g²`. -/
theorem overlap_one_basis {F : Gibbs.Op ι} (hF : F.IsHermitian) :
    overlap D 1 F = ∑ x : ι × ι, D.gibbs.p x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 / cosw D x := by
  have hs : ∀ i j, ‖D.toBasis F j i‖ = ‖D.toBasis F i j‖ := by
    intro i j
    rw [← (D.toBasis_hermitian hF).apply i j, norm_star]
  have h1 : overlap D 1 F = ∑ x : ι × ι, sv D x.1 * sv D x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 := by
    rw [overlap_eq, ContinuousLinearMap.one_apply, sform, ← D.trace_toBasis, Fintype.sum_prod_type]
    simp only [D.toBasis_mul, root_basis, Matrix.trace, Matrix.diag_apply]
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, diagonal_mul, ← (D.toBasis_hermitian hF).apply j i, Complex.star_def]
    have e : (sv D i : ℂ) * D.toBasis F i j * sv D j * (starRingEnd ℂ) (D.toBasis F i j) =
        ((sv D i * sv D j : ℝ) : ℂ) * (D.toBasis F i j * (starRingEnd ℂ) (D.toBasis F i j)) := by
      push_cast
      ring
    rw [e, Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ∑ x : ι × ι, D.gibbs.p x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 / cosw D x =
      ∑ x : ι × ι, D.gibbs.p x.1 * ‖D.toBasis F x.1 x.2‖ ^ 2 / cosw D x := by
    rw [← Equiv.sum_comp (Equiv.prodComm ι ι)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hs x.1 x.2, show x.swap = (x.2, x.1) from rfl, cosw_swap D x.2 x.1]
  have h3 : 2 * overlap D 1 F = ∑ x : ι × ι, D.gibbs.p x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 / cosw D x +
      ∑ x : ι × ι, D.gibbs.p x.1 * ‖D.toBasis F x.1 x.2‖ ^ 2 / cosw D x := by
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h4 := sv_mul_cosw D x.1 x.2
    have h5 : cosw D x ≠ 0 := (zero_lt_one.trans_le (one_le_cosw D x)).ne'
    rw [Prod.mk.eta] at h4
    rw [← add_div, eq_div_iff h5]
    linear_combination (2 * ‖D.toBasis F x.1 x.2‖ ^ 2) * h4
  rw [← h2] at h3
  linarith

end Norms
end ThermalForms

end Multipliers

section Comparison
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ThermalForms

/-! ### The two forms along the path `e^{-u G₀} F` -/

section Path
variable (D : Gibbs.Energy ι)

theorem schur_schur (m₁ m₂ : ι × ι → ℝ) (F : Gibbs.Op ι) :
    schur D m₁ (schur D m₂ F) = schur D (fun x => m₁ x * m₂ x) F := by
  refine basis_ext D fun i j => ?_
  rw [schur_basis, schur_basis, schur_basis, Complex.ofReal_mul, mul_assoc]

variable [Nonempty ι]

/-- The functional `Z ↦ Re Tr Z`. -/
def reTr : Gibbs.Op ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => (trace Z).re
      map_add' := fun A B => by rw [trace_add, Complex.add_re]
      map_smul' := fun r A => by
        rw [trace_smul, RingHom.id_apply]
        exact Complex.smul_re r _ }

theorem hasDerivAt_sform_mul {A B : ℝ → Gibbs.Op ι} {A' B' : Gibbs.Op ι} {u : ℝ} (hA : HasDerivAt A A' u)
    (hB : HasDerivAt B B' u) : HasDerivAt (fun u => (sform D (A u) (B u)).re)
      ((sform D A' (B u)).re + (sform D (A u) B').re) u := by
  have h := reTr.hasFDerivAt.comp_hasDerivAt u
    (((hA.const_mul (gibbsRoot D)).mul_const (gibbsRoot D)).mul hB)
  rw [map_add] at h
  exact h

theorem tendsto_sform {A B : ℝ → Gibbs.Op ι} (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun u => (sform D (A u) (B u)).re) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u => gibbsRoot D * A u * gibbsRoot D * B u) atTop
      (𝓝 (gibbsRoot D * 0 * gibbsRoot D * 0)) :=
    ((tendsto_const_nhds.mul hA).mul tendsto_const_nhds).mul hB
  have h2 := (reTr.continuous.tendsto _).comp h1
  rw [Matrix.mul_zero, map_zero] at h2
  exact h2

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem hasDerivAt_exp_neg_mul (c u : ℝ) :
    HasDerivAt (fun u => Real.exp (-(u * c))) (-(c * Real.exp (-(u * c)))) u := by
  have h := ((hasDerivAt_id' u).mul_const c).fun_neg.exp
  convert h using 1
  ring

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem hasDerivAt_exp_neg (u : ℝ) : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-u)) u := by
  have h := (hasDerivAt_id' u).fun_neg.exp
  convert h using 1
  ring

/-- The path `e^{-u G₀} F`. -/
def path (F : Gibbs.Op ι) (u : ℝ) : Gibbs.Op ι := schur D (fun x => Real.exp (-(u * cosw D x))) F

omit [Nonempty ι] in
theorem path_hermitian {F : Gibbs.Op ι} (hF : F.IsHermitian) (u : ℝ) : (path D F u).IsHermitian :=
  schur_hermitian D (fun i j => by rw [cosw_swap]) hF

omit [Nonempty ι] in
theorem hasDerivAt_weight (x : ι × ι) (u : ℝ) : HasDerivAt (fun u => Real.exp (-(u * cosw D x)))
    (-(cosw D x * Real.exp (-(u * cosw D x)))) u := hasDerivAt_exp_neg_mul _ u

omit [Nonempty ι] in
theorem tendsto_weight (x : ι × ι) : Tendsto (fun u => Real.exp (-(u * cosw D x))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (zero_lt_one.trans_le (one_le_cosw D x)))

omit [Nonempty ι] in
theorem tendsto_map_path (T : Gibbs.Generator ι) (F : Gibbs.Op ι) :
    Tendsto (fun u => T (path D F u)) atTop (𝓝 0) := tendsto_map_schur D T F fun x => tendsto_weight D x

omit [Nonempty ι] in
theorem path_zero (F : Gibbs.Op ι) : path D F 0 = F := by
  have : (fun x : ι × ι => Real.exp (-(0 * cosw D x))) = fun _ => (1 : ℝ) := by
    funext x
    rw [zero_mul, neg_zero, Real.exp_zero]
  rw [path, this, schur_const, Complex.ofReal_one, one_smul]

/-- Along the path the derivative of `(F, 𝒢 F)_s` is `-2 ℰ(F)`. -/
theorem hasDerivAt_energy {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian) {F : Gibbs.Op ι}
    (hF : F.IsHermitian) (u : ℝ) :
    HasDerivAt (fun u => -(sform D (path D F u) (Gibbs.CKG.generator D P (path D F u))).re)
      (-2 * jumpForm D P (path D F u)) u := by
  set L := Gibbs.CKG.generator D P with hL
  set X := path D F u with hX
  set Y := schur D (cosw D) X with hY
  have hXh : X.IsHermitian := path_hermitian D hF u
  have e : schur D (fun x => -(cosw D x * Real.exp (-(u * cosw D x)))) F = -Y := by
    rw [schur_neg, hY, hX, path, schur_schur]
  have h1 : HasDerivAt (path D F) (-Y) u := by
    have h := hasDerivAt_map_schur D 1 F fun x => hasDerivAt_weight D x u
    rw [e] at h
    exact h
  have h2 : HasDerivAt (fun u => L (path D F u)) (L (-Y)) u := by
    have h := hasDerivAt_map_schur D L F fun x => hasDerivAt_weight D x u
    rw [e] at h
    exact h
  have h3 := (hasDerivAt_sform_mul D h1 h2).neg
  have n1 : ∀ A B : Gibbs.Op ι, sform D (-A) B = -sform D A B := fun A B => by
    rw [sform, sform, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, trace_neg]
  have n2 : ∀ A B : Gibbs.Op ι, sform D A (-B) = -sform D A B := fun A B => by
    rw [sform, sform, Matrix.mul_neg, trace_neg]
  have e1 : (sform D Y (L X)).re = (trace (D.gibbs.mat * (X * L X))).re := by
    have h4 := trace_swap D hXh (generator_hermitian D P hXh)
    rw [hY, sform_cosw, Complex.div_ofNat_re, Complex.add_re, h4]
    ring
  have e2 : sform D X (L Y) = sform D Y (L X) := by rw [sform_balance D hP, sform_comm]
  convert h3 using 1
  rw [map_neg, n1, n2, e2, Complex.neg_re, e1, jumpForm_eq D hP hXh]
  ring

theorem gibbsNorm_schur (m : ι × ι → ℝ) (F : Gibbs.Op ι) : gibbsNorm D (schur D m F) ^ 2 =
    ∑ x : ι × ι, D.gibbs.p x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 * m x ^ 2 := by
  rw [gibbsNorm_basis]
  refine sum_congr rfl fun x _ => ?_
  rw [schur_basis, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Splitting `e^{-u} F` off the path. -/
theorem jumpForm_path_le {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian) (hP2 : ∀ k, P k * P k = 1)
    (F : Gibbs.Op ι) (u : ℝ) : jumpForm D P (path D F u) ≤ 2 * (Real.exp (-u) ^ 2 * jumpForm D P F) +
      4 * Fintype.card κ * ∑ x : ι × ι, D.gibbs.p x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 *
        (Real.exp (-(u * cosw D x)) - Real.exp (-u)) ^ 2 := by
  have e : path D F u = (Real.exp (-u) : ℂ) • F +
      schur D (fun x => Real.exp (-(u * cosw D x)) - Real.exp (-u)) F := by
    rw [← schur_const, ← schur_add, path]
    congr 1
    funext x
    ring
  have h1 := jumpForm_add_le D hP hP2 ((Real.exp (-u) : ℂ) • F)
    (schur D (fun x => Real.exp (-(u * cosw D x)) - Real.exp (-u)) F)
  have h2 := jumpForm_le D hP hP2 (schur D (fun x => Real.exp (-(u * cosw D x)) - Real.exp (-u)) F)
  rw [gibbsNorm_schur] at h2
  rw [jumpForm_smul, ← e] at h1
  linarith

/-- The integral `∫ (e^{-s c} - e^{-s})² ds` over `s ≥ u`. -/
def tailInt (c u : ℝ) : ℝ := Real.exp (-(u * c)) ^ 2 / (2 * c) -
  2 * (Real.exp (-u) * Real.exp (-(u * c))) / (1 + c) + Real.exp (-u) ^ 2 / 2

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem hasDerivAt_tailInt {c : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (tailInt c) (-(Real.exp (-(u * c)) - Real.exp (-u)) ^ 2) u := by
  have h1 := hasDerivAt_exp_neg_mul c u
  have h2 := hasDerivAt_exp_neg u
  have h3 := (((h1.pow 2).div_const (2 * c)).sub (((h2.mul h1).const_mul 2).div_const (1 + c))).add
    ((h2.pow 2).div_const 2)
  convert h3 using 1
  have : 1 + c ≠ 0 := by positivity
  field_simp
  ring

theorem tendsto_tailInt {c : ℝ} (hc : 0 < c) : Tendsto (tailInt c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => Real.exp (-(u * c))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)
  have h2 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 := (((h1.pow 2).div_const (2 * c)).sub (((h2.mul h1).const_mul 2).div_const (1 + c))).add
    ((h2.pow 2).div_const 2)
  simpa using h3

theorem tailInt_zero_le {c : ℝ} (hc : 1 ≤ c) : tailInt c 0 ≤ (1 - 1 / c) / 2 := by
  have h0 : 0 < c := by linarith
  have h1 : 1 / c ≤ 2 / (1 + c) := by
    rw [div_le_div_iff₀ h0 (by linarith)]
    linarith
  unfold tailInt
  simp only [zero_mul, neg_zero, Real.exp_zero, one_pow, mul_one]
  have h2 : 1 / (2 * c) = 1 / c / 2 := by field_simp
  rw [h2]
  linarith

end Path
end ThermalForms
open ThermalForms

variable [Nonempty ι]

/-- **Lemma 7.** `(F, 𝒢 F)_s ≤ 2 ℰ(F) + 4 N (‖F‖_g² - (F, F)_s)` for every Hermitian `F` and `N` Hermitian
jumps with square one. The generator is `-𝒢`, so the left side is the negative of its overlap. -/
theorem neg_overlap_generator_le (D : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    (hP2 : ∀ k, P k * P k = 1) {F : Gibbs.Op ι} (hF : F.IsHermitian) :
    -overlap D (Gibbs.CKG.generator D P) F ≤
      2 * jumpForm D P F + 4 * Fintype.card κ * (gibbsNorm D F ^ 2 - overlap D 1 F) := by
  set w : ι × ι → ℝ := fun x => D.gibbs.p x.2 * ‖D.toBasis F x.1 x.2‖ ^ 2 with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => mul_nonneg (D.gibbs.pos _) (sq_nonneg _)
  have hc : ∀ x, 0 < cosw D x := fun x => zero_lt_one.trans_le (one_le_cosw D x)
  -- a function of `u` that increases to zero
  set Φ : ℝ → ℝ := fun u => -(sform D (path D F u) (Gibbs.CKG.generator D P (path D F u))).re -
    2 * jumpForm D P F * Real.exp (-u) ^ 2 - 8 * Fintype.card κ * ∑ x, w x * tailInt (cosw D x) u with hΦ
  have hd : ∀ u, HasDerivAt Φ (-2 * jumpForm D P (path D F u) + 4 * jumpForm D P F * Real.exp (-u) ^ 2 +
      8 * Fintype.card κ * ∑ x, w x * (Real.exp (-(u * cosw D x)) - Real.exp (-u)) ^ 2) u := by
    intro u
    have h1 := hasDerivAt_energy D hP hF u
    have h2 := hasDerivAt_exp_neg u
    have h3 : HasDerivAt (fun u => ∑ x, w x * tailInt (cosw D x) u)
        (∑ x, w x * -(Real.exp (-(u * cosw D x)) - Real.exp (-u)) ^ 2) u :=
      HasDerivAt.fun_sum fun x _ => (hasDerivAt_tailInt (hc x) u).const_mul (w x)
    have h4 := (h1.sub ((h2.pow 2).const_mul (2 * jumpForm D P F))).sub
      (h3.const_mul (8 * (Fintype.card κ : ℝ)))
    convert h4 using 1
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hmono : Monotone Φ := monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => by
    rw [(hd u).deriv]
    have := jumpForm_path_le D hP hP2 F u
    simp only [hw]
    linarith
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have h1 := tendsto_map_path D 1 F
    simp only [ContinuousLinearMap.one_apply] at h1
    have h2 := tendsto_map_path D (Gibbs.CKG.generator D P) F
    have h3 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have h4 : Tendsto (fun u => ∑ x, w x * tailInt (cosw D x) u) atTop (𝓝 (∑ x, w x * 0)) :=
      tendsto_finset_sum _ fun x _ => (tendsto_tailInt (hc x)).const_mul (w x)
    have h5 := ((tendsto_sform D h1 h2).neg.sub ((h3.pow 2).const_mul (2 * jumpForm D P F))).sub
      (h4.const_mul (8 * (Fintype.card κ : ℝ)))
    simpa using h5
  have h0 : Φ 0 ≤ 0 := hmono.ge_of_tendsto hlim 0
  have h1 : ∑ x, w x * tailInt (cosw D x) 0 ≤ (gibbsNorm D F ^ 2 - overlap D 1 F) / 2 := by
    rw [gibbsNorm_basis, overlap_one_basis D hF, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_left (tailInt_zero_le (one_le_cosw D x)) (hw0 x)).trans_eq ?_
    simp only [hw]
    ring
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * Fintype.card κ)
  simp only [hΦ, path_zero, neg_zero, Real.exp_zero, one_pow, mul_one] at h0
  rw [overlap_eq]
  linarith

/-- The generator `𝒢` is nonnegative: `0 ≤ (F, 𝒢 F)_s` for Hermitian `F`. -/
theorem neg_overlap_generator_nonneg (D : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    {F : Gibbs.Op ι} (hF : F.IsHermitian) : 0 ≤ -overlap D (Gibbs.CKG.generator D P) F := by
  have hd := hasDerivAt_energy D hP hF
  have hanti : Antitone fun u => -(sform D (path D F u) (Gibbs.CKG.generator D P (path D F u))).re :=
    antitone_of_deriv_nonpos (fun u => (hd u).differentiableAt) fun u => by
      rw [(hd u).deriv]
      linarith [jumpForm_nonneg D P (path D F u)]
  have h1 := tendsto_map_path D 1 F
  simp only [ContinuousLinearMap.one_apply] at h1
  have h2 := (tendsto_sform D h1 (tendsto_map_path D (Gibbs.CKG.generator D P) F)).neg
  rw [neg_zero] at h2
  have h3 := hanti.le_of_tendsto h2 0
  simp only [path_zero] at h3
  exact h3

section Final
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (ℳ : Measurement ι I 𝒜)

/-- `‖F‖_g² ≤ E_π f²` for `F = ∑ f(z) M_z`, by compression. -/
theorem Measurement.gibbsNorm_obs_le (D : Gibbs.Energy ι) (f : (I → 𝒜) → ℝ) :
    gibbsNorm D (ℳ.obs f) ^ 2 ≤ mean (ℳ.law D) fun z => f z ^ 2 := by
  refine le_trans (le_of_eq ?_) (ℳ.trace_obs_gibbs_le D f)
  rw [gibbsNorm_sq, hs_root_eq, (ℳ.obs_isHermitian f).eq, ← Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc]

/-- **Eqs. (45) and (46).** For `E_π f² = 1`, `F = ∑ f(z) M_z` and `t ≥ 0`,
`1 - (F, 𝒬_t F)_s ≤ (1 + 4 N t) (1 - (F, F)_s) + 2 t ℰ(F)`. -/
theorem Measurement.one_sub_overlap_le (D : Gibbs.Energy ι) {P : κ → Gibbs.Op ι}
    (hP : ∀ k, (P k).IsHermitian) (hP2 : ∀ k, P k * P k = 1) {f : (I → 𝒜) → ℝ}
    (hf : mean (ℳ.law D) (fun z => f z ^ 2) = 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - overlap D (Gibbs.flow (Gibbs.CKG.generator D P) t) (ℳ.obs f) ≤
      (1 + 4 * t * Fintype.card κ) * (1 - overlap D 1 (ℳ.obs f)) + 2 * t * jumpForm D P (ℳ.obs f) := by
  have hF := ℳ.obs_isHermitian f
  have h1 := one_sub_overlap_flow_le D hP hF ht
  have h2 := neg_overlap_generator_le D hP hP2 hF
  have h3 := ℳ.gibbsNorm_obs_le D f
  rw [hf] at h3
  have h4 : (4 * Fintype.card κ : ℝ) * (gibbsNorm D (ℳ.obs f) ^ 2 - overlap D 1 (ℳ.obs f)) ≤
      4 * Fintype.card κ * (1 - overlap D 1 (ℳ.obs f)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h4)) ht
  linarith

end Final

end Comparison

end LocalExpectations
