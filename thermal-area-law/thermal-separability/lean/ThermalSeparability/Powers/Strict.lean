import ThermalSeparability.Powers.Transport

/-! Strict trace tests, including the zero-weight case of a contraction. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

omit [DecidableEq A] in
theorem psd_vanish (h : X.PosSemidef) (e : X.trace.re ≤ 0) : X = 0 := by
  have k := Complex.nonneg_iff.mp h.trace_nonneg
  exact h.trace_eq_zero_iff.mp (Complex.ext (le_antisymm e k.1) k.2.symm)

theorem faithful_vanish (h : X.PosDef) (g : Y.PosSemidef)
    (e : (trace (X * Y)).re ≤ 0) : Y = 0 := by
  let B := pw (1/2) X
  have p := pw_pd h (1/2)
  have he : Bᴴ * B = X := by
    unfold B
    rw [p.1.eq,pw_mul h,show (1:ℝ)/2+1/2=1 by norm_num,pw_one h]
  have k := g.mul_mul_conjTranspose_same B
  have eq : B * Y * Bᴴ = 0 := psd_vanish k (by rwa [trace_mul_cycle,he])
  apply (show IsUnit B from p.isUnit).mul_left_cancel
  apply (show IsUnit Bᴴ from p.isUnit.star).mul_right_cancel
  rw [eq,mul_zero,zero_mul]

theorem quadratic_vanish (h : X.PosDef) (g : Y.IsHermitian)
    (e : (trace (Y * X * Y)).re ≤ 0) : Y = 0 := by
  have hy : (Y * Yᴴ).PosSemidef := posSemidef_self_mul_conjTranspose _
  have eq := faithful_vanish h hy (by rwa [g.eq,trace_mul_cycle',←Matrix.mul_assoc])
  rw [g.eq] at eq
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [g.eq,eq,trace_zero])

theorem inverse_gap (h : X.PosDef) (hx : ‖X‖ ≤ 1) :
    (X⁻¹ * (1-X)).PosSemidef := by
  have he : X⁻¹ * (1-X) = hermFn h.1 (fun a => a⁻¹ + -1) := by
    rw [Matrix.mul_sub,mul_one,inv_mul h.isUnit,inverse_spec h,hermFn_add,hermFn_const,
      Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,sub_eq_add_neg]
  rw [he]
  apply hermFn_posSemidef
  intro i
  have e : 1 ≤ (h.1.eigenvalues i)⁻¹ :=
    one_le_inv₀ (h.eigenvalues_pos i) |>.mpr ((top_eigen_le h i).trans hx)
  linarith

theorem force_identity (h : X.PosDef) (hx : ‖X‖ ≤ 1) (g : Y.PosDef)
    (e : (trace (Y * (X⁻¹ * (1-X)))).re ≤ 0) : X = 1 := by
  have he := faithful_vanish g (inverse_gap h hx) e
  have k := (isUnit_nonsing_inv_iff.mpr h.isUnit).mul_left_cancel (he.trans (mul_zero _).symm)
  exact (sub_eq_zero.mp k).symm

theorem right_min {f : ℝ → ℝ} {s a : ℝ} (h : HasDerivAt f a s)
    (he : ∀ᶠ x in 𝓝[>] s, f s ≤ f x) : 0 ≤ a := by
  have d := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono s (show Set.Ioi s ⊆ {s}ᶜ from fun _ h => (ne_of_gt h)))
  apply ge_of_tendsto d
  filter_upwards [he,self_mem_nhdsWithin] with x hx hxs
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (le_of_lt hxs))

theorem linear_path (X Y : Op A) :
    HasDerivAt (fun s : ℝ => X + s • Y) Y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X

theorem push_direction (h : X.PosDef) (g : Y.IsHermitian) :
    ∃ M : ℝ → Op A, M 0 = X ∧ HasDerivAt M Y 0 ∧ ∀ᶠ s in 𝓝 0, (M s).PosDef := by
  let D := ((2:ℂ)⁻¹) • (Y * X⁻¹)
  let L := fun s : ℝ => (1:Op A) + s • D
  have he : L 0 = 1 := by unfold L; erw [zero_smul,add_zero]
  have hd : HasDerivAt L D 0 := linear_path _ _
  have hp : ∀ᶠ s in 𝓝 0, IsUnit (L s) :=
    hd.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [he];exact isUnit_one))
  refine ⟨fun s => push (L s) X,by dsimp only; rw [he,push_one],?_,hp.mono fun _ hu => push_pd h hu⟩
  have he' : D * X + X * Dᴴ = Y := by
    unfold D
    rw [Matrix.smul_mul,Matrix.mul_assoc,inv_mul h.isUnit,mul_one,conjTranspose_smul,
      conjTranspose_mul,h.1.inv.eq,g.eq,Matrix.mul_smul,←Matrix.mul_assoc,mul_inv h.isUnit,one_mul]
    simp only [Complex.star_def,map_inv₀,map_ofNat,← add_smul]
    rw [show (2:ℂ)⁻¹+(2:ℂ)⁻¹=1 by norm_num,one_smul]
  exact he' ▸ push_path hd he X

end ThermalSeparability.Powers
