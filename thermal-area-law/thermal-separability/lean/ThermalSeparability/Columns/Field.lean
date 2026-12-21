import ThermalSeparability.Columns.Angles

/-! Families of columns holomorphic in a strip parameter. Every finite
vertical strip admits a crude bound. All later dimension-independent
bounds will use the exact norms on the two edges. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {M N : ℂ → I → Op X}

structure Field (M : ℂ → I → Op X) : Prop where
  diff : ∀ i, Differentiable ℂ fun z => M z i
  bound : ∀ r : ℝ, 0 ≤ r → ∃ b : ℝ, 0 ≤ b ∧ ∀ z : ℂ, |z.re| ≤ r → ∀ i, ‖M z i‖ ≤ b

def stack (I X : Type) [Fintype I] [Fintype X] [DecidableEq X] :
    (I → Op X) →L[ℂ] Matrix (I × X) X ℂ :=
  (show (I → Op X) →ₗ[ℂ] Matrix (I × X) X ℂ from
    { toFun := col
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

omit [DecidableEq I] in
theorem col_bound (F : I → Op X) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖F i‖ ≤ b) :
    ‖col F‖ ≤ ‖stack I X‖ * b :=
  ((stack I X).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hb).mpr h) (norm_nonneg _))

omit [DecidableEq I] [Fintype I] in
theorem Field.sub (h : Field M) (g : Field N) : Field (fun z => M z-N z) where
  diff i := (h.diff i).sub (g.diff i)
  bound r hr := by
    obtain ⟨a,ha,h₁⟩ := h.bound r hr
    obtain ⟨b,hb,h₂⟩ := g.bound r hr
    exact ⟨a+b,by positivity,fun z hz i => (norm_sub_le _ _).trans
      (add_le_add (h₁ z hz i) (h₂ z hz i))⟩

omit [DecidableEq I] [Fintype I] in
theorem Field.affine (h : Field M) (a b : ℂ) (g : a.im = 0) :
    Field (fun z => M (b+a*z)) where
  diff i := (h.diff i).comp (by fun_prop : Differentiable ℂ (fun z => b+a*z))
  bound r hr := by
    obtain ⟨C,hc,k⟩ := h.bound (|b.re|+|a.re| * r) (by positivity)
    refine ⟨C,hc,fun z hz i => k _ ?_ _⟩
    rw [Complex.add_re,Complex.mul_re,g,zero_mul,sub_zero]
    exact (abs_add_le _ _).trans (by rw [abs_mul];gcongr)

omit [DecidableEq I] [Fintype I] in
theorem Field.shift (h : Field M) (b : ℂ) : Field (fun z => M (b-z)) := by
  simpa [sub_eq_add_neg] using h.affine (-1) b (by simp)

omit [DecidableEq I] [Fintype I] in
theorem Field.rotate (h : Field M) (U : Op X) : Field (fun z => Locality.rotate U (M z)) where
  diff i := ((differentiable_const _).mul (h.diff i)).mul (differentiable_const _)
  bound r hr := by
    obtain ⟨C,hc,k⟩ := h.bound r hr
    refine ⟨‖U‖*C*‖Uᴴ‖,by positivity,fun z hz i => ?_⟩
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (k _ hz _) (norm_nonneg _))) (norm_nonneg _))

omit [DecidableEq I] [Fintype I] in
theorem Field.cont (h : Field M) : Continuous M :=
  continuous_pi fun i => (h.diff i).continuous

omit [DecidableEq I] in
theorem Field.col_bound (h : Field M) (r : ℝ) (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, |z.re| ≤ r → ‖col (M z)‖ ≤ K := by
  obtain ⟨b,hb,e⟩ := h.bound r hr
  exact ⟨‖stack I X‖*b,by positivity,fun _ hz => Columns.col_bound _ hb (e _ hz)⟩

theorem cp_cap (ρ : State X) {z : ℂ} {r : ℝ} (h : -r ≤ z.re) :
    ‖cp ρ z‖ ≤ ‖cp ρ (-r)‖ := by
  have hp : 0 ≤ (z+(r:ℂ)).re := by simp;linarith
  conv_lhs => rw [show z = z+(r:ℂ) + -(r:ℂ) by ring,←cp_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ((cp_ball _ hp).op hp))

omit [DecidableEq I] [Fintype I] in
theorem Field.weighted (h : Field M) (hp : ρ.Faithful) :
    Field (fun z i => cp ρ z * M z i * cp ρ (1/2-z)) where
  diff i := by
    have k : Differentiable ℂ (cp ρ) := fun z => (cp_deriv hp z).differentiableAt
    exact (k.mul (h.diff i)).mul (k.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 1/2-z)))
  bound r hr := by
    obtain ⟨C,hc,k⟩ := h.bound r hr
    refine ⟨‖cp ρ (-r)‖*C*‖cp ρ (-r)‖,by positivity,fun z hz i => ?_⟩
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (cp_cap _ (abs_le.mp hz).1) (k z hz i) (norm_nonneg _) (norm_nonneg _)))
      (cp_cap _ ?_) (norm_nonneg _) (by positivity))
    simp;linarith [(abs_le.mp hz).2]

omit [DecidableEq I] [Fintype I] in
theorem Field.entire (h : Field M) : Entire (fun z => col (M z)) :=
  fun i j => entry_diff (h.diff i.1) i.2 j

theorem Field.hs_bound (h : Field M) (r : ℝ) (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, |z.re| ≤ r → matHsNorm (col (M z)) ≤ K := by
  have hi : ∀ v : Matrix (I × X) X ℂ, matHsNorm v ≤ ‖v‖ * matHsNorm (1:Op X) := by
    intro v
    simpa only [Matrix.mul_one] using matHsNorm_mul_le_opNorm_mul_hsNorm v (1:Op X)
  obtain ⟨b,hb,e⟩ := h.col_bound r hr
  exact ⟨b*matHsNorm (1:Op X),mul_nonneg hb (matHsNorm_nonneg _),fun _ hz => (hi _).trans
    (mul_le_mul_of_nonneg_right (e _ hz) (matHsNorm_nonneg _))⟩

end ThermalSeparability.Columns
