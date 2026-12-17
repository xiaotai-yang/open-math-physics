import Magnets.Noise.Shell

/-! # Integrating the variance produced during the evolution -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

section
open NormedSpace
variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

def sqErr (L : E →L[ℂ] E) (X : E) := L X*X + X*L X - L (X*X)

lemma sq_deriv_complex (L : E →L[ℂ] E) (X : E) (t u : ℂ) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp ((t-z) • L)
      (NormedSpace.exp (z • L) X * NormedSpace.exp (z • L) X))
      (NormedSpace.exp ((t-u) • L) (sqErr L (NormedSpace.exp (u • L) X))) u := by
  have f := (hasDerivAt_exp_smul_const L (t-u)).scomp u ((hasDerivAt_id' u).const_sub t)
  have g := orbit_complex_deriv L X u
  have h := f.clm_apply (g.mul g)
  simp only [Function.comp_def,neg_smul,one_smul,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,Pi.mul_apply] at h
  simpa only [sqErr, map_sub, sub_eq_neg_add, map_add, map_neg] using h

lemma sq_deriv_gen (L : E →L[ℂ] E) (X : E) (φ : E →L[ℂ] ℂ) (t u : ℝ) :
    HasDerivAt (fun z : ℝ => φ (evolution L (t-z) (evolution L z X * evolution L z X)))
      (φ (evolution L (t-u) (sqErr L (evolution L u X)))) u := by
  have h := φ.hasFDerivAt.comp_hasDerivAt (u:ℂ) (sq_deriv_complex L X t u)
  simpa only [Function.comp_def,evolution,Complex.ofReal_sub] using h.comp_ofReal

end

theorem variance_growth {X : Op S.Space} (ht : 0 ≤ t) {C v : ℝ}
    (hc : 0 ≤ C) (hv : 0 ≤ v) (h : ∀ s, 0 ≤ s →
      ‖defectSq (flow S.sampler s X) S.sampler‖ ≤ C*exp (v*s)) :
    ‖flow S.sampler t X * flow S.sampler t X - flow S.sampler t (X*X)‖ ≤
      2*C * exp ((v+1)*t) := by
  have b (s : ℝ) (p : s ∈ Set.Icc 0 t) :
      ‖flow S.sampler (t-s) (defectSq (flow S.sampler s X) S.sampler)‖ ≤
        2*C * (exp ((v+1)*s) * (v+1)) := by
    refine (CKG.flow_bound _ _ (sub_nonneg.mpr p.2) _).trans
      ((mul_le_mul_of_nonneg_left (h s p.1) zero_le_two).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) p.1)).trans
      (le_mul_of_one_le_right (exp_nonneg _) (by linarith))
  obtain ⟨φ,hφ,r⟩ := exists_dual_vector'' ℂ
    (flow S.sampler t X * flow S.sampler t X - flow S.sampler t (X*X))
  have vφ (Y : Op S.Space) : ‖φ Y‖ ≤ ‖Y‖ :=
    (φ.le_opNorm Y).trans ((mul_le_mul_of_nonneg_right hφ (norm_nonneg Y)).trans_eq (one_mul _))
  have e := norm_change ht (sq_deriv_gen S.sampler X φ t) (exp_barrier (2*C) (v+1))
    (fun s hs => (vφ _).trans (b s hs))
  rw [sub_self,sub_zero,evolution_zero,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    ← map_sub] at e
  unfold flow at r
  rw [r,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at e
  exact e.trans (sub_le_self _ (by positivity))

theorem Cone.bank_variance (k : Cone d R J) :
    ∃ W : ℝ, 0 < W ∧ ∀ (S : Sample d), RangeOn S.sites S.D R → Incident S.sites S.D J →
      ∀ (D : Finset S.sites) (P : ∀ x, Probe S x) {t : ℝ}, 0 ≤ t →
      let X := bank D P
      ‖flow S.sampler t X * flow S.sampler t X - flow S.sampler t (X*X)‖ ≤
        W * S.size * exp ((8*k.M+1)*t) := by
  obtain ⟨U,hU,z⟩ := k.noise
  have := k.K_pos
  have := k.M_pos
  refine ⟨2*(U*(8*k.K)^2),by positivity,fun S hr hj D P t ht => ?_⟩
  dsimp only
  rw [mul_assoc 2]
  apply variance_growth ht (by positivity) (by positivity)
  intro s hs
  refine (z S hr hj _ _ (by positivity : 0 ≤ 8 * exp (4*k.M*s) * k.K)
    (k.oscillation D P hr hj hs)).trans ?_
  rw [show 8*k.M*s = 4*k.M*s+4*k.M*s by ring,exp_add]
  exact le_of_eq (by ring)

end Magnets
