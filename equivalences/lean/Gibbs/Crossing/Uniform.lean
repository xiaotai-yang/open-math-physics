import Gibbs.Crossing.Scales

/-! # Average trace discrepancy on every fixed patch is of order one over square root radius -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

open Response Filter

def totalError (H : Sample d) (I : Region d) (r ℓ : ℕ)
    (E : Exterior H.sites (hood H.sites I r)) :=
  ∑ x ∈ hood H.sites I (r/2), discrepancy ℓ (changed H E) H.target x

def Average (F : Family d) :=
  ∀ α ℓ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop,
    ∀ H ∈ F, ∀ I : Region d, I ⊆ H.sites → I.Nonempty → Small I (α*r) →
    ∀ E : Exterior H.sites (hood H.sites I r),
    totalError H I r ℓ E * √(r:ℝ) ≤ K*(r:ℝ)^d

theorem _root_.Gibbs.Robust.average (h : Robust F) (k : Regular F) : Average F := by
  obtain ⟨R,J,b⟩ := k
  intro α ℓ
  obtain ⟨A,p,y⟩ := h.fixed_patches b ℓ
  obtain ⟨M,w⟩ := eventually_atTop.mp y
  let v := √(33*((R:ℝ)+1))
  have u : 0 < v := by unfold v; positivity
  refine ⟨A*v*(2*(α:ℝ)+5)^d,by positivity,?_⟩
  filter_upwards [scale ℓ R M,eventually_ge_atTop 1] with r z e H m I i n j E
  obtain ⟨s,t,o,a,l⟩ := z
  have q := w s t H m (hood H.sites I (r/2)) (hood H.sites I r)
    hood_sub (double_hood a) hood_sub E
  refine (mul_le_mul q l (by positivity) (by positivity)).trans ?_
  change A/s * ((hood H.sites I r).card:ℝ) * (v*s) ≤ _
  calc
    _ = A*v*((hood H.sites I r).card:ℝ) := by field_simp
    _ ≤ A*v*((2*(α:ℝ)+5)^d * (r:ℝ)^d) :=
        mul_le_mul_of_nonneg_left (clip j n i e) (by positivity)
    _ = _ := by ring

end Gibbs.Crossing
