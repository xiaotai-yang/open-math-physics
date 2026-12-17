import Magnets.Flow.Budget

/-! # Exponentially weighted majorants for the unused spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)

def weight (a : ℝ) (i j : Λ) := exp (a*rad i.val j.val)

lemma weight_sym (a : ℝ) (i j : Λ) : weight a i j = weight a j i := by
  rw [weight,rad_symm,weight]

lemma weight_min (h : 0 ≤ a) (i j : Λ) : 1 ≤ weight a i j :=
  one_le_exp_iff.mpr (by positivity)

lemma triangle (h : 0 ≤ a) (i j k : Λ) :
    weight a i j ≤ weight a i k * weight a k j := by
  have e : (rad i.val j.val:ℝ) ≤ rad i.val k.val + (rad k.val j.val:ℝ) := by
    exact_mod_cast rad_diff i.val (nearby.mp (le_refl (rad k.val j.val)))
  rw [weight,weight,weight,← exp_add,exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left e h

structure Guard (s : Site 2 → ℝ) (a C : ℝ) (L : Finset Λ)
    (A : Op (Bits Λ)) (B : Λ → Λ → ℝ) : Prop where
  net : Network s A
  mass : 0 < value A
  rate : 0 < a
  fund : Budget C L B
  dom : ∀ ⦃i⦄, i ∈ L → ∀ ⦃j⦄, j ∈ L → ∀ ⦃P Q⦄,
    Point s i P → Point s j Q → (i = j → P = Q) →
      weight a i j * √(gap A P Q) ≤ B i j

namespace Guard

lemma mean (g : Guard s a C L A B) (i₀ : i ∈ L) (p : Point s i P) :
    |obs A P| ≤ C := by
  have e := g.dom i₀ i₀ p p (fun _ => rfl)
  rw [diagonal p] at e
  apply le_trans _ (e.trans (g.fund.entry i₀ i₀))
  exact le_mul_of_one_le_left (abs_nonneg _) (weight_min g.rate.le i i)

lemma half (g : Guard s a C L A B) (h : Tiny δ C) (i₀ : i ∈ L)
    (p : Point s i P) (e : |t| ≤ δ) : 1/2 ≤ ratio A P t := by
  have b := mul_le_mul e (g.mean i₀ p) (abs_nonneg _) h.pos.le
  rw [← abs_mul] at b
  rw [ratio]
  linarith only [(abs_le.mp (b.trans h.bound)).1]

lemma dim (g : Guard s a C L A B) (h : Tiny δ C) (i₀ : i ∈ L)
    (p : Point s i P) (e : |t| ≤ δ) : |t| / ratio A P t ≤ 2*δ := by
  have v := g.half h i₀ p e
  rw [div_le_iff₀ (by linarith : 0 < ratio A P t)]
  linarith only [e,mul_le_mul_of_nonneg_left v h.pos.le]

end Guard
end Magnets.Lee.Flow
