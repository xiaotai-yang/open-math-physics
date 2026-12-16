import Gibbs.Feedback.Composition
import Gibbs.Flux.Field

/-! # One exact change of state with both error estimates -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open CkgGap
variable [Nonempty μ] {k : ℕ}

def price (k : ℝ) (δ : ℝ) := 1 + (4*k+8*k^4)*Real.sqrt δ

private lemma account {s l x y d z : ℝ} (u : 0 < s)
    (h : 2*(s^2*s⁻¹)*a ≤ l+s^2*((s⁻¹)^2+2*s⁻¹*(2*d))+(s^2)^3*(s⁻¹)^2*z)
    (e : z ≤ 6*d) (f : x-y ≤ 2*d) :
    2*s*a ≤ l+s^4*(y-x)+(1+(4*s+8*s^4)*d) := by
  rw [show s^2*s⁻¹ = s by field_simp,
    show s^2*((s⁻¹)^2+2*s⁻¹*(2*d)) = 1+4*s*d by field_simp;ring,
    show (s^2)^3*(s⁻¹)^2 = s^4 by field_simp] at h
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ s^4 by positivity),
    mul_le_mul_of_nonneg_left f (show 0 ≤ s^4 by positivity)]

lemma stage_cost (p : ρ.mat.PosDef) (q : σ.mat.PosDef) (v : 0 < k)
    (g : Tower ρ.mat σ.mat S (k^2) Q) (x : ‖X‖ ≤ 1) :
    Cost ρ.mat σ.mat Q X k (price k (trNorm (ρ.mat-σ.mat))) := by
  intro Y y
  have u : 0 < (k:ℝ) := by exact_mod_cast v
  have h := changed g p q ((le_abs_self _).trans (m_unit ρ x x))
    (fun _ z => continuity ρ σ z x) (inv_nonneg.mpr u.le) y
  push_cast at h
  exact account u h (deficit ρ σ x) ((le_abs_self _).trans (continuity ρ σ x x))

theorem stage (p : ρ.mat.PosDef) (q : σ.mat.PosDef) (v : 0 < k)
    (h : Reset ρ.mat σ.mat T) :
    ∃ P Q, Link ρ.mat σ.mat P Q ∧
      (∀ X, T X = X → Cost ρ.mat σ.mat Q X k 0) ∧
      (∀ X, ‖X‖ ≤ 1 → Cost ρ.mat σ.mat Q X k (price k (trNorm (ρ.mat-σ.mat)))) := by
  obtain ⟨S,s⟩ := h.exists_link p q
  obtain ⟨P,Q,f,g⟩ := iterate p q s (k^2)
  refine ⟨P,Q,f,?_,fun _ x => stage_cost p q v g x⟩
  intro X x Y _
  have u := retained g p q s x (Nat.cast_nonneg k) Y
  push_cast at u
  rw [show (k:ℝ)^2*k^2 = k^4 by ring] at u
  rw [add_zero]
  exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.price p q x) (by positivity)))

end Gibbs.Feedback
