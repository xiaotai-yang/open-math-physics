import ThermalSeparability.Powers.Modular

/-!
The two-power estimate on the triangle x,y ≥ 0, x+y ≤ 1/2. At each
vertex the weighted norm is a single marginal expectation. No Schmidt
extension of the operator on the other side is needed.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

open Complex.HadamardThreeLines
variable {ρ : State A} {P Q : Site A}

theorem lp_diff (h : ρ.Faithful) (P : Site A) : Differentiable ℂ (liftPower P ρ) :=
  fun z => (alg_deriv P.inc (cp_deriv (P.faithful h) z)).differentiableAt

theorem turn_diff (h : ρ.Faithful) (P : Site A)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℂ → Op A} (hm : Differentiable ℂ M) :
    Differentiable ℂ (fun z => turn P ρ (f z) (M z)) :=
  (((lp_diff h P).comp hf.neg).mul hm).mul ((lp_diff h P).comp hf)

theorem mean_diff (ρ : State A) {M : ℂ → Op A} (hm : Differentiable ℂ M) :
    Differentiable ℂ (fun z => ρ.mean (M z)) :=
  fun z => (trace_deriv ((hm z).hasDerivAt.const_mul ρ.mat)).differentiableAt

def size (P : Site A) (ρ : State A) := ‖cp (P.red ρ) (-1)‖

theorem lp_bound (P : Site A) (ρ : State A) {z : ℂ} (h : -(1/2) ≤ z.re) :
    ‖liftPower P ρ z‖ ≤ size P ρ := by
  have b := cp_neg_bound (P.red ρ) (z := -z) (by rw [Complex.neg_re];linarith)
  rw [neg_neg] at b
  exact (embed_norm _ _).trans b

theorem turn_bound (P : Site A) (ρ : State A) {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2)
    {b : ℝ} (h : ‖X‖ ≤ b) :
    ‖turn P ρ z X‖ ≤ size P ρ * b * size P ρ := by
  have hp := (norm_nonneg _).trans h
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
    (lp_bound P ρ (by rw [Complex.neg_re];linarith)) h (norm_nonneg _) (norm_nonneg _)))
    (lp_bound P ρ (by linarith)) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hp))

def pair (P Q : Site A) (ρ : State A) (X Y : Op A) (u v : ℂ) :=
  ρ.mean (turn Q ρ v (turn P ρ u X) * Y)

theorem interpolate_pair (h : ρ.Faithful)
    {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (k : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      (a z).re ∈ Set.Icc (0:ℝ) (1/2) ∧ (b z).re ∈ Set.Icc (0:ℝ) (1/2))
    (l : ∀ z : ℂ, z.re = 0 → ‖pair P Q ρ X Y (a z) (b z)‖ ≤ 1)
    (r : ∀ z : ℂ, z.re = 1 → ‖pair P Q ρ X Y (a z) (b z)‖ ≤ 1)
    (s : ℝ) (hl : 0 ≤ s) (hr : s ≤ 1) : ‖pair P Q ρ X Y (a s) (b s)‖ ≤ 1 := by
  let f := fun z => pair P Q ρ X Y (a z) (b z)
  have hd : Differentiable ℂ f :=
    mean_diff _ ((turn_diff h _ hb (turn_diff h _ ha (differentiable_const _))).mul
      (differentiable_const _))
  have hc : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨size Q ρ*(size P ρ*‖X‖*size P ρ)*size Q ρ*‖Y‖,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,y⟩ := k z hz.1 hz.2
    exact (ρ.mean_bound _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (turn_bound _ _ y.1 y.2 (turn_bound _ _ x.1 x.2 (le_refl _))) (norm_nonneg _)))
  have h' := norm_le_interp_of_mem_verticalClosedStrip₀₁' (f := f) (z := s)
    ⟨hl,hr⟩ hd.diffContOnCl hc l r
  rwa [one_rpow,one_rpow,one_mul] at h'

theorem half_pair (h : ρ.Faithful) (k : P.Before Q) (m : P.Contains X)
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (u v : ℂ)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (e : u.re+v.re = 1/2) :
    ‖pair P Q ρ X Y u v‖ ≤ 1 := by
  let a := fun z : ℂ => z/2 + u.im * Complex.I
  let b := fun z : ℂ => (1-z)/2 + v.im * Complex.I
  have ea (z : ℂ) : (a z).re = z.re/2 := by simp [a]
  have eb (z : ℂ) : (b z).re = (1-z.re)/2 := by simp [b]
  have hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      (a z).re ∈ Set.Icc (0:ℝ) (1/2) ∧ (b z).re ∈ Set.Icc (0:ℝ) (1/2) := by
    intro z hz hl
    rw [ea,eb];simp only [Set.mem_Icc];constructor <;> constructor <;> linarith
  have bound (Z : Op A) (hZ : ‖Z‖ ≤ 1) : (ρ.mean (Zᴴ * Z)).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    apply (ρ.mean_bound _).trans
    apply (norm_mul_le _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact mul_le_one₀ hZ (norm_nonneg _) hZ
  have left (z : ℂ) (hz : z.re = 0) : ‖pair P Q ρ X Y (a z) (b z)‖ ≤ 1 := by
    apply cauchy_factor _ _ hy
    rw [turn_half h ((turn_inside m ρ _).mono k) (by rw [eb,hz];norm_num)]
    exact bound _ (turn_contraction _ _ (by rw [ea,hz];norm_num) hx)
  have right (z : ℂ) (hz : z.re = 1) : ‖pair P Q ρ X Y (a z) (b z)‖ ≤ 1 := by
    apply cauchy_factor _ _ hy
    rw [turn_isometric h ((turn_inside m ρ _).mono k) (by rw [eb,hz];norm_num),
      turn_half h m (by rw [ea,hz])]
    exact bound _ hx
  have hm := interpolate_pair h (by unfold a;fun_prop) (by unfold b;fun_prop) hb left right
    (2*u.re) (by positivity) (by linarith)
  have h₁ : a ↑(2*u.re) = u := by
    rw [← Complex.re_add_im u]; simp [a]
  have h₂ : b ↑(2*u.re) = v := by
    change (1-↑(2*u.re:ℝ))/2 + v.im * Complex.I = v
    rw [show (1-↑(2*u.re:ℝ):ℂ)/2 = v.re by
      rw [show v.re = (1-2*u.re)/2 by linarith];push_cast;rfl,Complex.re_add_im]
  rwa [h₁,h₂] at hm



theorem two_powers (h : ρ.Faithful) (k : P.Before Q) (m : P.Contains X)
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (e : f+g = 1)
    {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) :
    ‖pair P Q ρ X Y ((f:ℂ)*z) ((g:ℂ)*z)‖ ≤ 1 := by
  let a := fun w : ℂ => (f:ℂ)*(w/2 + z.im * Complex.I)
  let b := fun w : ℂ => (g:ℂ)*(w/2 + z.im * Complex.I)
  have ea (w : ℂ) : (a w).re = f*(w.re/2) := by simp [a]
  have eb (w : ℂ) : (b w).re = g*(w.re/2) := by simp [b]
  have hb : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      (a w).re ∈ Set.Icc (0:ℝ) (1/2) ∧ (b w).re ∈ Set.Icc (0:ℝ) (1/2) := by
    intro w hw hl
    rw [ea,eb]
    refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩⟩ <;> nlinarith
  have left (w : ℂ) (hw : w.re = 0) : ‖pair P Q ρ X Y (a w) (b w)‖ ≤ 1 := by
    apply (ρ.mean_bound _).trans
    apply (norm_mul_le _ _).trans
    exact mul_le_one₀ (turn_contraction _ _ (by rw [eb,hw];ring)
      (turn_contraction _ _ (by rw [ea,hw];ring) hx)) (norm_nonneg _) hy
  have right (w : ℂ) (hw : w.re = 1) : ‖pair P Q ρ X Y (a w) (b w)‖ ≤ 1 := by
    apply half_pair h k m hx hy
    · rw [ea,hw];positivity
    · rw [eb,hw];positivity
    · rw [ea,eb,hw];linarith
  have H := interpolate_pair h (by unfold a;fun_prop) (by unfold b;fun_prop) hb left right
    (2*z.re) (by positivity) (by linarith)
  have he : (↑(2*z.re:ℝ):ℂ) / 2 + z.im * Complex.I = z := by
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),Complex.re_add_im]
  unfold a b at H
  rwa [he] at H

end ThermalSeparability.Powers
