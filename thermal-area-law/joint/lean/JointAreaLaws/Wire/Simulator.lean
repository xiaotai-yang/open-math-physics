import JointAreaLaws.Wire.Tuning

/-! Scalar blocks of a local replacement of a product interaction.
The same bound holds with arbitrary quantum systems attached at either
end, by passing to the endpoint projections. -/
noncomputable section
namespace JointAreaLaws.Wire.Line
open Gibbs Matrix Real Lower
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} (G : Line n) {w a b ε : ℝ}

def block (w a b : ℝ) := G.D.H.mat + G.perturbation w a b

theorem block_lower (ha : a^2 = 1) (hb : b^2 = 1)
    (he : error n w ≤ ε) (he' : ε ≤ 1/4) (x : PathBits n → ℂ) :
    ε*form G.D.H.mat x + (G.shift w + w*a*b - 16*ε*|w|)*mass x ≤ form (G.block w a b) x := by
  have hε := (error_nn _ _).trans he
  have hk : Response G.D (G.perturbation w a b) (G.correction w a b) := G.response _ _
  obtain ⟨h₁,h₂⟩ := G.perturb_bound w a b ha hb
  apply le_trans _ (hk.lower hε he' (h₁.trans he) x)
  have h := hk.energy_bound.trans h₂
  rw [← G.tuned w a b ha hb]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hε) (mass_nn x)]

theorem state_normal (w a b : ℝ) : mass (G.state w a b) = 1 :=
  (G.response _ _).trial_unit

theorem state_upper (ha : a^2 = 1) (hb : b^2 = 1)
    (he : error n w ≤ ε) (he' : ε ≤ 1/4) :
    form (G.block w a b) (G.state w a b) ≤ G.shift w + w*a*b + 8*ε*|w| := by
  have hk : Response G.D (G.perturbation w a b) (G.correction w a b) := G.response _ _
  obtain ⟨h₁,h₂⟩ := G.perturb_bound w a b ha hb
  apply (hk.trial_upper (h₁.trans he) (by linarith)).trans
  rw [G.tuned w a b ha hb]
  linarith [mul_le_mul_of_nonneg_left h₂ ((error_nn _ _).trans he)]

theorem state_overlap {a' b' : ℝ} (ha : a^2 = 1) (hb : b^2 = 1)
    (ha' : a'^2 = 1) (hb' : b'^2 = 1) (he : error n w ≤ ε) :
    ‖pair (G.state w a b) (G.state w a' b') - 1‖ ≤ 3*ε^2 := by
  exact (G.response _ _).trial_overlap (G.response _ _)
    ((G.perturb_bound w a b ha hb).1.trans he) ((G.perturb_bound w a' b' ha' hb').1.trans he)

theorem shift_small (w : ℝ) : |G.shift w| ≤ 4*|w| := by
  have h : form G.D.H.mat G.u ≤ (n:ℝ)+1 := by
    simpa only [G.inlet_norm,one_pow,mul_one] using G.response_left.energy_bound
  have h' : form G.D.H.mat G.v ≤ (n:ℝ)+1 := by
    simpa only [G.outlet_norm,one_pow,mul_one] using G.response_right.energy_bound
  have h₀ := add_nonneg (G.D.energy_nn G.u) (G.D.energy_nn G.v)
  rw [shift,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) h₀)]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h h') (sq_nonneg (coupling n w)),
    coupling_sq n w,abs_nonneg w]

end JointAreaLaws.Wire.Line
