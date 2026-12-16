import Gibbs.Screen.Entropy

/-! # Uniform collar width and minimum piece scale -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
def Scale (d a b N : ℕ) (C c δ : ℝ) :=
  ∀ {Λ I : Region d} {l : ℕ}, N ≤ l → I.Nonempty → Small I (a*l) → I.card ≤ a*l →
    Small I (b*l) ∧ corr I (belt Λ I (b*l)) (b*l) C c ≤ δ

lemma scale (d a : ℕ) (p : 0 < C) (q : 0 < c) (z : 0 < δ) :
    ∃ b N : ℕ, 0 < b ∧ Scale d a b N C c δ := by
  obtain ⟨b,h,k,e⟩ := exponent q a
  obtain ⟨D,m,g⟩ := bound_from_card (d := 2*d) p (show 0 < c/2 by positivity) 5
  obtain ⟨N,w⟩ := exp_eventually_small m (show 0 < c/2/2 by positivity) z
  refine ⟨b,N,k,?_⟩
  intro Λ I l x n y u
  have i : Small I (b*l) := fun x v y' j => (y x v y' j).mono (Nat.mul_le_mul_right l h)
  refine ⟨i,?_⟩
  let s := b*l
  let t := I.card * (belt Λ I s).card
  have r := (g s t (card_belt Λ n i)).trans (w s (x.trans (Nat.le_mul_of_pos_left l k)))
  calc
    _ = C * (t:ℝ) * (4^I.card * exp (-c*(s:ℝ))) := by
      rw [corr,bound]
      unfold t s
      simp only [Nat.cast_mul]
      ring
    _ ≤ C * (1+t:ℝ) * exp (-(c/2)*(s:ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) p.le)
        (e _ _ u) (by positivity) (by positivity)
    _ ≤ δ := r

end Gibbs.Screen
