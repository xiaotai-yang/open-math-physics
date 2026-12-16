import Gibbs.Spectral.Diagonal

/-! # Poincaré and exponential estimates from the same eigenbasis -/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Gibbs.Spectral
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (k : InnerProductSpace.Core ℂ V) (T U : V →ₗ[ℂ] V) {γ t : ℝ}

theorem estimates (h : ∀ x y, k.inner (T x) y = k.inner x (T y))
    (p : ∀ x (z : ℝ), x ≠ 0 → T x = (z : ℂ) • x → γ ≤ z)
    (ht : 0 ≤ t) (q : ∀ x (z : ℝ), T x = (z:ℂ) • x → U x = (exp (-z*t):ℂ) • x) :
    (∀ x, γ * (k.inner x x).re ≤ (k.inner x (T x)).re) ∧
    (∀ x y, ‖k.inner x (U y)‖ ≤ exp (-γ*t) * (√(k.inner x x).re * √(k.inner y y).re)) := by
  letI : InnerProductSpace.Core ℂ V := k
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore k.toCore
  have s : T.IsSymmetric := h
  have n := rfl (a := Module.finrank ℂ V)
  let b := s.eigenvectorBasis n
  let a := s.eigenvalues n
  have e : ∀ i, T (b i) = (a i:ℂ) • b i := s.apply_eigenvectorBasis n
  have m (i) : γ ≤ a i := p _ _ (s.hasEigenvector_eigenvectorBasis n i).2 (e i)
  refine ⟨low b e m, fun x y => ?_⟩
  have u (i) : U (b i) = (exp (-(a i)*t) : ℂ) • b i := q _ _ (e i)
  have w (i) : |exp (-(a i)*t)| ≤ exp (-γ*t) := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (m i)) ht)
  exact high b u w (exp_nonneg _) x y

end Gibbs.Spectral
