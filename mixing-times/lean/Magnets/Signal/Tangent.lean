import Magnets.Time.Basic

/-! # One tangent-line estimate for both energy and time -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

lemma tangent (a z t : ℝ) :
    exp (-a*t) * (1+a*t-t*z) ≤ exp (-z*t) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a*t-z*t)) (exp_nonneg (-a*t))
  rwa [← exp_add,show -a*t+(a*t-z*t) = -z*t by ring,
    show a*t-z*t+1 = 1+a*t-t*z by ring] at h

section
open scoped InnerProductSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem spectral_tangent (k : InnerProductSpace.Core ℂ V) (T U : V →ₗ[ℂ] V)
    (s : ∀ x y, k.inner (T x) y = k.inner x (T y))
    (q : ∀ x (z : ℝ), T x = (z:ℂ) • x → U x = (exp (-z*t):ℂ) • x)
    (a : ℝ) (x : V) :
    exp (-a*t) * ((1+a*t) * (k.inner x x).re - t * (k.inner x (T x)).re) ≤
      (k.inner x (U x)).re := by
  letI : InnerProductSpace.Core ℂ V := k
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore k.toCore
  have h : T.IsSymmetric := s
  have n := rfl (a := Module.finrank ℂ V)
  let b := h.eigenvectorBasis n
  let f := h.eigenvalues n
  have e : ∀ i, T (b i) = (f i:ℂ) • b i := h.apply_eigenvectorBasis n
  have u (i) : U (b i) = (exp (-(f i)*t) : ℂ) • b i := q _ _ (e i)
  change exp _ * ((1+a*t) * (⟪x,x⟫_ℂ).re - t * (⟪x,T x⟫_ℂ).re) ≤ (⟪x,U x⟫_ℂ).re
  have kx : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [kx,← b.sum_sq_norm_inner_right,Spectral.expansion b e,
    Spectral.expansion b u,Complex.re_sum,Complex.re_sum,mul_sum,mul_sum,
    ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← inner_conj_symm x (b i),Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
  exact (le_of_eq (by ring : _ = exp (-a*t) * (1+a*t-t*f i) * ‖⟪b i,x⟫_ℂ‖^2)).trans
    (mul_le_mul_of_nonneg_right (tangent _ _ _) (sq_nonneg _))

end

lemma time_tangent {A : Op S.Space} (hA : S.target.mean A = 0) (a t : ℝ) :
    exp (-a*t) * ((1+a*t) * (S.energy.form A A).re -
      t * (S.energy.form A (-S.sampler A)).re) ≤
    (S.energy.form A (flow S.sampler t A)).re := by
  have h (x y : S.energy.centered) :
      S.energy.form (-S.sampler x.val) y.val = S.energy.form x.val (-S.sampler y.val) := by
    rw [← neg_one_smul ℂ (S.sampler x.val),← neg_one_smul ℂ (S.sampler y.val),
      Energy.form_smul_left,Energy.form_smul,S.reversible,map_neg,map_one]
  have q (x : S.energy.centered) (z : ℝ)
      (u : S.energy.negateOn S.stationary x = (z:ℂ) • x) :
      S.energy.evolveOn S.stationary t x = (exp (-z*t):ℂ) • x := by
    have e : -S.sampler x.val = (z:ℂ) • x.val := congrArg Subtype.val u
    have p : S.sampler x.val = -(z:ℂ) • x.val := by
      rw [neg_smul,← e]
      exact (neg_neg (S.sampler x.val)).symm
    apply Subtype.ext
    change flow S.sampler t x.val = (exp (-z*t):ℂ) • x.val
    rw [flow_mode S.sampler p,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      neg_mul,neg_mul,mul_comm]
  exact spectral_tangent S.energy.innerCore (S.energy.negateOn S.stationary)
    (S.energy.evolveOn S.stationary t) h q a ⟨A,hA⟩

end Magnets
