import Gibbs.Insertion.Strip

/-! # Turning an imaginary translate bound into a strict improvement -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

def Shifted (f : ℂ → ℂ) (M β ρ K L : ℝ) := ∀ z : ℂ, z.re ∈ band → |z.im| ≤ ρ →
  ‖f z‖ ≤ K*exp ((height M β (rim z.re) + spread β ρ)*L)

theorem interior (b : 0 < M) (p : 0 < β) (j : 0 < ρ) (i : ρ ≤ 1/4)
    (m : 0 ≤ K) (w : 1 ≤ L) (a : Differentiable ℂ f)
    (h : Shifted f M β ρ K L) (l : τ ∈ band) (u : M⁻¹ ≤ rim τ) :
    ‖f τ‖ ≤ exp (-spread β ρ) * (K*exp (height M β (rim τ)*L)) := by
  obtain ⟨t,o,k⟩ := rim_sign τ
  let v := step M (rim τ)
  let g (z : ℂ) := f ((τ:ℂ)+(↑(t*v):ℂ)*z)
  have y : Differentiable ℂ g := by unfold g; fun_prop
  rw [show (τ:ℂ) = (τ:ℂ)+(↑(t*v):ℂ)*0 by simp]
  apply gain b p j (by linarith) (rim_range l).1 m w y
  intro z e
  obtain ⟨r,r₁,r₂⟩ := fit b l u i j.le
  have s : |t*v| = v := by rw [abs_mul,o,one_mul,abs_of_nonneg r]
  have t₁ : |t*v*z.re| ≤ rim τ := by
    rw [abs_mul,s]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans e.le) r).trans r₂
  have t₂ : |t*v*z.im| ≤ ρ := by
    rw [abs_mul,s]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans e.le) r).trans
      (mul_le_of_le_one_left j.le r₁)
  let z' : ℂ := (τ:ℂ)+(↑(t*v):ℂ)*z
  have c₁ : z'.re = τ+t*v*z.re := by simp [z']
  have c₂ : z'.im = t*v*z.im := by simp [z']
  have e₁ : z'.re ∈ band := c₁.symm ▸ inside l t₁
  refine ⟨rim z'.re,(rim_range e₁).1,?_,h z' e₁ (by rwa [c₂])⟩
  rw [c₁,mul_assoc]
  exact k _

end Gibbs.Insertion

