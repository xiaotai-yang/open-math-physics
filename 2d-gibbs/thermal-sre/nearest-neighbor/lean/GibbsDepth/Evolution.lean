import GibbsDepth.Model
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real-time evolution and Duhamel's formula

`evo H t X = e^{itH} X e^{-itH}` is the evolution `τ_t^H(X)` of Eq. (93), for any finite matrix
size. It is an algebra automorphism with the group law in `t`. For Hermitian `H` it also preserves
adjoints and the operator norm.

`evo_sub_evo` is Duhamel's formula, Eq. (94). Its integrand contains the commutator of `H' - H`
with one evolution inside another one. For a norm bound the outer evolution can be dropped, so
only `H'` has to be Hermitian and nothing else about it is used.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution `τ_t^H(X) = e^{itH} X e^{-itH}` of Eq. (93). -/
def evo (H : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * t) • H) * X * NormedSpace.exp (-(Complex.I * t) • H)

/-! ### The exponential factors -/

namespace EvoAux

theorem exp_mul_exp_neg (H : Matrix n n ℂ) (c : ℂ) :
    NormedSpace.exp (c • H) * NormedSpace.exp (-c • H) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left c).smul_right (-c)), ← add_smul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem exp_neg_mul_exp (H : Matrix n n ℂ) (c : ℂ) :
    NormedSpace.exp (-c • H) * NormedSpace.exp (c • H) = 1 := by
  simpa only [neg_neg] using exp_mul_exp_neg H (-c)

theorem exp_smul_add (H : Matrix n n ℂ) (c d : ℂ) :
    NormedSpace.exp ((c + d) • H) = NormedSpace.exp (c • H) * NormedSpace.exp (d • H) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left c).smul_right d)]

theorem conjTranspose_exp_I {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((Complex.I * t) • H))ᴴ = NormedSpace.exp (-(Complex.I * t) • H) := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  simp

/-- The chain rule for `e^{c f(s) H}`. -/
theorem hasDerivAt_exp_comp (H : Matrix n n ℂ) (c : ℂ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => NormedSpace.exp ((c * f s) • H))
      ((c * f') • (H * NormedSpace.exp ((c * f t) • H))) t := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Matrix n n ℂ)
  have h := ((hasDerivAt_exp_smul_const' (c • H) (f t : ℂ)).scomp (f t)
    Complex.ofRealCLM.hasDerivAt).scomp t hf
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
    smul_smul, mul_comm _ c] at h
  rwa [Matrix.smul_mul, ← Complex.coe_smul, smul_smul, mul_comm (f' : ℂ)] at h

end EvoAux
open EvoAux

/-- `e^{itH}` is unitary if `H` is Hermitian. -/
theorem exp_I_smul_mem_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • H) ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_exp_I hH]
  exact ⟨exp_neg_mul_exp H _, exp_mul_exp_neg H _⟩

/-- `e^{-itH}` is unitary if `H` is Hermitian. -/
theorem exp_neg_I_smul_mem_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * t) • H) ∈ unitary (Matrix n n ℂ) := by
  rw [← conjTranspose_exp_I hH]
  exact Unitary.star_mem (exp_I_smul_mem_unitary hH t)

/-! ### Algebra of the evolution -/

section Algebra
variable (H : Matrix n n ℂ) (s t : ℝ) (X Y : Matrix n n ℂ)

theorem evo_add : evo H t (X + Y) = evo H t X + evo H t Y := by
  simp only [evo, Matrix.mul_add, Matrix.add_mul]

theorem evo_sub : evo H t (X - Y) = evo H t X - evo H t Y := by
  simp only [evo, Matrix.mul_sub, Matrix.sub_mul]

theorem evo_neg : evo H t (-X) = -evo H t X := by
  simp only [evo, Matrix.mul_neg, Matrix.neg_mul]

theorem evo_smul (c : ℂ) : evo H t (c • X) = c • evo H t X := by
  simp only [evo, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem evo_map_zero : evo H t 0 = 0 := by
  simp only [evo, Matrix.mul_zero, Matrix.zero_mul]

theorem evo_sum {ι : Type*} (F : Finset ι) (f : ι → Matrix n n ℂ) :
    evo H t (∑ i ∈ F, f i) = ∑ i ∈ F, evo H t (f i) := by
  simp only [evo, Matrix.mul_sum, Matrix.sum_mul]

theorem evo_mul : evo H t (X * Y) = evo H t X * evo H t Y := by
  have h := exp_neg_mul_exp H (Complex.I * t)
  simp only [evo, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (NormedSpace.exp (-(Complex.I * t) • H)), h, Matrix.one_mul]

@[simp] theorem evo_one : evo H t 1 = 1 := by
  rw [evo, Matrix.mul_one, exp_mul_exp_neg]

/-- The evolution of a commutator is the commutator of the evolutions. -/
theorem evo_commutator :
    evo H t (X * Y - Y * X) = evo H t X * evo H t Y - evo H t Y * evo H t X := by
  rw [evo_sub, evo_mul, evo_mul]

/-- The group law. -/
theorem evo_evo : evo H s (evo H t X) = evo H (s + t) X := by
  have h1 : Complex.I * ((s + t : ℝ) : ℂ) = Complex.I * s + Complex.I * t := by push_cast; ring
  have h2 : -(Complex.I * s + Complex.I * t) = -(Complex.I * t) + -(Complex.I * s) := by ring
  rw [evo, evo, evo, h1, h2, exp_smul_add, exp_smul_add]
  simp only [Matrix.mul_assoc]

@[simp] theorem evo_zero : evo H 0 X = X := by
  simp [evo]

@[simp] theorem evo_neg_evo : evo H (-t) (evo H t X) = X := by
  rw [evo_evo, neg_add_cancel, evo_zero]

@[simp] theorem evo_evo_neg : evo H t (evo H (-t) X) = X := by
  rw [evo_evo, add_neg_cancel, evo_zero]

/-- Reversing the sign of the Hamiltonian reverses time. -/
theorem evo_neg_ham : evo (-H) t X = evo H (-t) X := by
  have h1 : (Complex.I * t) • -H = (Complex.I * ((-t : ℝ) : ℂ)) • H := by
    rw [smul_neg, ← neg_smul]; push_cast; ring_nf
  have h2 : -(Complex.I * t) • -H = -(Complex.I * ((-t : ℝ) : ℂ)) • H := by
    rw [smul_neg, ← neg_smul]; push_cast; ring_nf
  rw [evo, evo, h1, h2]

@[simp] theorem evo_zero_ham : evo 0 t X = X := by
  simp [evo]

theorem trace_evo : trace (evo H t X) = trace X := by
  rw [evo, trace_mul_cycle, exp_neg_mul_exp, Matrix.one_mul]

/-- The evolution as a linear map. -/
def evoLin : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := evo H t
  map_add' := evo_add H t
  map_smul' c X := evo_smul H t X c

@[simp] theorem evoLin_apply : evoLin H t X = evo H t X := rfl

end Algebra

/-! ### Commuting operators -/

section Commute
variable {H H₁ H₂ X B : Matrix n n ℂ} (t : ℝ)

/-- What commutes with the Hamiltonian does not evolve. -/
theorem evo_of_commute (h : Commute X H) : evo H t X = X := by
  rw [evo, ((h.smul_right _).exp_right).symm.eq, Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]

@[simp] theorem evo_self (H : Matrix n n ℂ) : evo H t H = H := evo_of_commute t (Commute.refl H)

/-- What commutes with `H` and `X` commutes with the evolution of `X`. -/
theorem commute_evo (h₁ : Commute B H) (h₂ : Commute B X) : Commute B (evo H t X) :=
  (((h₁.smul_right _).exp_right).mul_right h₂).mul_right (h₁.smul_right _).exp_right

/-- The evolution under a sum of commuting Hamiltonians is a composition. -/
theorem evo_add_of_commute (h : Commute H₁ H₂) :
    evo (H₁ + H₂) t X = evo H₁ t (evo H₂ t X) := by
  have h1 : ∀ c : ℂ, NormedSpace.exp (c • (H₁ + H₂)) =
      NormedSpace.exp (c • H₁) * NormedSpace.exp (c • H₂) := fun c => by
    rw [smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left c).smul_right c)]
  have h2 : ∀ c : ℂ, Commute (NormedSpace.exp (c • H₁)) (NormedSpace.exp (c • H₂)) := fun c =>
    ((h.smul_left c).smul_right c).exp
  rw [evo, evo, evo, h1, h1, (h2 (-(Complex.I * t))).eq]
  simp only [Matrix.mul_assoc]

/-- A part of the Hamiltonian that commutes with the rest and with the operator can be omitted. -/
theorem evo_add_eq_left (h : Commute H₂ H₁) (hX : Commute H₂ X) :
    evo (H₁ + H₂) t X = evo H₁ t X := by
  rw [evo_add_of_commute t h.symm, evo_of_commute t hX.symm]

end Commute

/-! ### Hermitian Hamiltonians -/

section Hermitian
variable {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ)
include hH

/-- The evolution preserves adjoints. -/
theorem evo_conjTranspose (X : Matrix n n ℂ) : evo H t Xᴴ = (evo H t X)ᴴ := by
  rw [evo, evo, conjTranspose_mul, conjTranspose_mul, ← conjTranspose_exp_I hH,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem evo_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) : (evo H t X).IsHermitian := by
  rw [IsHermitian, ← evo_conjTranspose hH, hX.eq]

theorem evo_mem_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    evo H t U ∈ unitary (Matrix n n ℂ) :=
  mul_mem (mul_mem (exp_I_smul_mem_unitary hH t) hU) (exp_neg_I_smul_mem_unitary hH t)

/-- The evolution is an isometry. -/
theorem norm_evo (X : Matrix n n ℂ) : ‖evo H t X‖ = ‖X‖ := by
  rw [evo, CStarRing.norm_mul_mem_unitary _ (exp_neg_I_smul_mem_unitary hH t),
    CStarRing.norm_mem_unitary_mul _ (exp_I_smul_mem_unitary hH t)]

/-- In the norm of a commutator the evolution can be moved to the other operator. -/
theorem norm_commutator_evo (A B : Matrix n n ℂ) :
    ‖evo H t A * B - B * evo H t A‖ = ‖evo H (-t) B * A - A * evo H (-t) B‖ := by
  rw [← norm_evo hH (-t) (evo H t A * B - B * evo H t A), evo_commutator, evo_neg_evo, norm_sub_rev]

end Hermitian

/-! ### Derivatives -/

section Derivative

/-- The derivative of the evolution of a varying operator over a varying time. -/
theorem hasDerivAt_evo_comp {H : Matrix n n ℂ} {f : ℝ → ℝ} {f' : ℝ} {Y : ℝ → Matrix n n ℂ}
    {Y' : Matrix n n ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => evo H (f s) (Y s))
      (evo H (f t) (Y' + (Complex.I * f') • (H * Y t - Y t * H))) t := by
  have h := ((hasDerivAt_exp_comp H Complex.I hf).mul hY).mul (hasDerivAt_exp_comp H (-Complex.I) hf)
  simp only [neg_mul] at h
  refine h.congr_deriv ?_
  have e : H * NormedSpace.exp ((Complex.I * f t) • H) = NormedSpace.exp ((Complex.I * f t) • H) * H :=
    ((Commute.refl H).smul_right _).exp_right.eq
  rw [evo, e]
  simp only [Pi.mul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_assoc, neg_smul, Matrix.mul_neg]
  abel

variable (H X : Matrix n n ℂ) (t : ℝ)

/-- The Heisenberg equation `d/dt τ_t(X) = i [H, τ_t(X)]`. -/
theorem hasDerivAt_evo :
    HasDerivAt (fun t => evo H t X) (Complex.I • (H * evo H t X - evo H t X * H)) t := by
  have h := hasDerivAt_evo_comp (H := H) (hasDerivAt_id' t) (hasDerivAt_const t X)
  rwa [zero_add, Complex.ofReal_one, mul_one, evo_smul, evo_commutator, evo_self] at h

/-- The same derivative with the generator inside the evolution. -/
theorem hasDerivAt_evo' :
    HasDerivAt (fun t => evo H t X) (Complex.I • evo H t (H * X - X * H)) t := by
  simpa only [evo_commutator, evo_self] using hasDerivAt_evo H X t

theorem continuous_evo : Continuous fun t => evo H t X :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evo H X t).continuousAt

variable {X}

theorem continuous_evo_comp {f : ℝ → ℝ} {Y : ℝ → Matrix n n ℂ} (hf : Continuous f)
    (hY : Continuous Y) : Continuous fun s => evo H (f s) (Y s) := by
  have hc : ∀ c : ℂ, Continuous fun s : ℝ => NormedSpace.exp ((c * s) • H) := fun c =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_comp H c (hasDerivAt_id' t)).continuousAt
  have h := (((hc Complex.I).comp hf).mul hY).mul ((hc (-Complex.I)).comp hf)
  simpa only [Function.comp_def, evo, neg_mul] using h

/-- The evolution can be applied under an integral. -/
theorem evo_integral {f : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    evo H t (∫ u in a..b, f u) = ∫ u in a..b, evo H t (f u) :=
  ((LinearMap.toContinuousLinearMap (evoLin H t)).intervalIntegral_comp_comm hf).symm

end Derivative

/-! ### Duhamel's formula -/

section Duhamel
variable (H H' P : Matrix n n ℂ)

theorem hasDerivAt_duhamel (v t : ℝ) :
    HasDerivAt (fun t => evo H' (v - t) (evo H t P))
      (-(Complex.I • evo H' (v - t) ((H' - H) * evo H t P - evo H t P * (H' - H)))) t := by
  refine (hasDerivAt_evo_comp ((hasDerivAt_id' t).const_sub v) (hasDerivAt_evo H P t)).congr_deriv ?_
  rw [← evo_smul, ← evo_neg]
  congr 1
  push_cast
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, mul_neg, mul_one, neg_smul]
  abel

theorem continuous_duhamel (v : ℝ) :
    Continuous fun t : ℝ => evo H' (v - t) ((H' - H) * evo H t P - evo H t P * (H' - H)) := by
  have h := continuous_evo H P
  exact continuous_evo_comp H' (by fun_prop) (by fun_prop)

/-- **Eq. (94).** Duhamel's formula for the difference of two evolutions. -/
theorem evo_sub_evo (v : ℝ) :
    evo H' v P - evo H v P = Complex.I • ∫ t in (0 : ℝ)..v,
      evo H' (v - t) ((H' - H) * evo H t P - evo H t P * (H' - H)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_duhamel H H' P v t)
    (((continuous_duhamel H H' P v).const_smul Complex.I).neg.intervalIntegrable 0 v)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul, sub_self, sub_zero, evo_zero,
    evo_zero] at h
  rw [← neg_sub, ← h]
  exact neg_neg _

variable {H'} (hH' : H'.IsHermitian)
include hH'

/-- The norm bound from Eq. (94). The evolution under `H'` is dropped by unitarity, so the
integrand contains only the evolution under `H`. -/
theorem norm_evo_sub_evo_le (v : ℝ) :
    ‖evo H' v P - evo H v P‖ ≤
      |∫ t in (0 : ℝ)..v, ‖(H' - H) * evo H t P - evo H t P * (H' - H)‖| := by
  rw [evo_sub_evo, norm_smul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_abs_integral_norm.trans_eq ?_
  simp only [norm_evo hH']

/-- The bound without locality: two evolutions differ by at most `2 |v| ‖H' - H‖ ‖P‖`. -/
theorem norm_evo_sub_evo_le_mul (hH : H.IsHermitian) (v : ℝ) :
    ‖evo H' v P - evo H v P‖ ≤ 2 * |v| * ‖H' - H‖ * ‖P‖ := by
  rw [evo_sub_evo, norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖H' - H‖ * ‖P‖)
    fun t _ => ?_).trans_eq (by rw [sub_zero]; ring)
  rw [norm_evo hH']
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  rw [norm_evo hH]
  ring

end Duhamel

end GibbsDepth
