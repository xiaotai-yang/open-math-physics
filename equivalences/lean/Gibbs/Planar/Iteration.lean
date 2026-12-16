import Gibbs.Planar.Ladder

/-! # Bounds uniform in every shell of a growing test -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

open Contraction
variable {d R r s n j α : ℕ} {F : Family d} {J K c γ ε : ℝ} {H : Sample d} {I S : Region d}

def price (d α : ℕ) (K c : ℝ) (n r : ℕ) : ℝ :=
  K * ((((2*(n+α*n+n)+1)^d : ℕ) : ℝ)^3) * exp (-c*r)

theorem steps (b : Bounds F R J) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ H ∈ F, ∀ {I : Region d} {α n r : ℕ}, I.Nonempty →
      Small I (α*n) → R ≤ r → ∀ γ : ℝ, γ ≤ 1 →
      Contracts H (hood H.sites I n) r γ (price d α K c n r) := by
  obtain ⟨K,c,p,q,t⟩ := b.shell_contraction
  refine ⟨K,c,p,q,?_⟩
  intro H f I α n r _x y u γ g A i z h t₀ B C w w₀ a
  have v := t H f u i z (B.shrink h hood_sub) (C.shrink h hood_sub)
    (1-γ) w (sub_nonneg.mpr g) w₀ t₀ (((shrunk h hood_sub).mpr a).subset annulus_sub)
  apply ((shrunk h hood_sub).mp v).relax
  apply add_le_add le_rfl
  have m := (card_le_card h).trans (small_card (small_hood y H.sites n)
    ((z.mono (sub_hood i)).mono h))
  unfold price
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr m) 3) p.le)
    (exp_pos _).le

def Shells (F : Family d) (α n r j : ℕ) (γ : ℝ) :=
  ∀ H ∈ F, ∀ I : Region d, I ⊆ H.sites → I.Nonempty → Small I (α*n) →
    ∃ A, Ladder H I (hood H.sites I n) r j γ A

theorem iteration (b : Bounds F R J) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (α n r j : ℕ) (γ : ℝ), R ≤ r →
    0 ≤ γ → γ ≤ 1 → Shells F α n r j γ →
    BoundaryAt F α n (2*((1-γ)^j + j*price d α K c n r)) := by
  obtain ⟨K,c,p,q,h⟩ := steps b
  refine ⟨K,c,p,q,?_⟩
  intro α n r j γ u v w g H f I i x y
  obtain ⟨A,t⟩ := g H f I i x y
  exact (contract_ladder (h H f x y u γ w) hood_sub v w
    (by unfold price; positivity) i x t).boundary

end Gibbs.Planar
