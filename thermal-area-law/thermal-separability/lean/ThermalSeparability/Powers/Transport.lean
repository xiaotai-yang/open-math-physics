import ThermalSeparability.Powers.Variation

/-! First variation under congruences. For a positive row Gram matrix
the factor 1/2 cancels the two contributions of a moving row operator. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {M : ℝ → Op A} {s a : ℝ} {u : ℝ → ℝ}

theorem inv_mul (h : IsUnit X) : X⁻¹ * X = 1 :=
  Matrix.nonsing_inv_mul X ((isUnit_iff_isUnit_det X).mp h)

theorem mul_inv (h : IsUnit X) : X * X⁻¹ = 1 :=
  Matrix.mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp h)

def push (T Z : Op A) : Op A := T * Z * Tᴴ

theorem push_pd (h : X.PosDef) (i : IsUnit Y) : (push Y X).PosDef :=
  (Matrix.IsUnit.posDef_star_right_conjugate_iff i).mpr h

@[simp] theorem push_one (X : Op A) : push 1 X = X := by simp [push]

omit [DecidableEq A] in
theorem push_mul (M N X : Op A) : push (M*N) X = push M (push N X) := by
  simp only [push,conjTranspose_mul,Matrix.mul_assoc]

theorem push_path (h : HasDerivAt M Y s) (e : M s = 1) (X : Op A) :
    HasDerivAt (fun r => push (M r) X) (Y*X + X*Yᴴ) s := by
  have g : HasDerivAt (fun r ↦ (M r)ᴴ) Yᴴ s :=
    (starL ℝ (A:=Op A)).hasFDerivAt.comp_hasDerivAt s h
  have k := (h.mul_const X).fun_mul g
  rw [e,conjTranspose_one,mul_one,one_mul] at k
  exact k

theorem density_commutes (h : X.PosDef) (t : ℝ) :
    X * density t X = density t X * X := by
  have g := pw_mul h t⁻¹ 1
  rw [add_comm,←pw_mul h,pw_one h] at g
  rw [density,Matrix.mul_smul,Matrix.smul_mul,g]

theorem density_star (h : X.PosDef) (t : ℝ) [Nonempty A] :
    (density t X)ᴴ = density t X := by
  rw [← soft_mat h]
  exact (pd_state (soft_faithful h t)).1.eq

omit [DecidableEq A] in
theorem re_trace_star (h : X.IsHermitian) (Y : Op A) :
    (trace (X * Yᴴ)).re = (trace (X * Y)).re := by
  rw [show X * Yᴴ = (Y * X)ᴴ by rw [conjTranspose_mul,h.eq],trace_conjTranspose,trace_mul_comm X Y]
  rfl

theorem congruence_pair (h : X.PosDef) (t : ℝ) (Y : Op A) [Nonempty A] :
    (trace (density t X * (Y*X+X*Yᴴ) * X⁻¹)).re =
    2*(trace (density t X * Y)).re := by
  rw [Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re,Matrix.mul_assoc,
    Matrix.mul_assoc,mul_inv h.isUnit,mul_one,← Matrix.mul_assoc (density _ _) X,
    ← density_commutes h,trace_mul_cycle,←Matrix.mul_assoc,inv_mul h.isUnit,
    one_mul,re_trace_star (show (density t X).IsHermitian from density_star h t)]
  ring

theorem push_fee [Nonempty A] (h : X.PosDef) (hm : HasDerivAt M Y s) (e : M s = 1)
    (hu : HasDerivAt u a s) (ht : 0 < u s) :
    HasDerivAt (fun r => fee (u r) (push (M r) X))
      (2*((soft h (u s)).mean Y).re + a * S (soft h (u s))) s := by
  have hp : ∀ᶠ r in 𝓝 s, IsUnit (M r) :=
    hm.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [e];exact isUnit_one))
  have hk := fee_deriv (show (push (M s) X).PosDef by rw [e,push_one];exact h)
    (hp.mono fun r hr => push_pd h hr) (push_path hm e X) hu ht
  rw [e,push_one,congruence_pair h,entropyRate_eq h ht] at hk
  rwa [State.mean,soft_mat]

omit [DecidableEq A] in
theorem rescale_push {c : ℝ} (M X : Op A) :
    push ((c:ℂ) • M) X = ((c^2:ℝ):ℂ) • push M X := by
  simp only [push,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul,sq]

end ThermalSeparability.Powers
