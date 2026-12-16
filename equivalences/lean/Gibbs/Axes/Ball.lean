import Gibbs.Axes.Neighbors

/-! # Commutator control on growing balls -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}

open Patch Direct Weight Sandwich
variable {D G : Layout d} {i : I ⊆ Λ} {u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ}
  {X Y : Op (D.V Λ)}

lemma cost_pos (d q : ℕ) : 0 < nearCost d q := by unfold nearCost;positivity

lemma Bare.ball [Nonempty μ] {v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ}
    (h : Bare H v x q b) (p : 0 ≤ b) (y : Site d) :
    Ball (D := Layout.data d) H v y (d+q) (nearCost d q * b * width x y ^ q) := by
  intro n m
  have u (z : Λ) (k : z.val ∈ each Λ (4*n) y) :
      b * width x z.val ^ q ≤ b * (width x y ^ q * (9*(n:ℝ))^q) :=
    mul_le_mul_of_nonneg_left (growth m k) p
  obtain ⟨B,s,l⟩ := witness (H := H) v (hood_sub : each Λ (4*n) y ⊆ Λ)
    (fun z k j => (h z j).1.trans (u z k)) (fun z k j => (h z j).2.trans (u z k))
  refine ⟨B,s,l.trans ?_⟩
  have v₀ := Weight.pos x y
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pop m Λ y)
    (show (0:ℝ) ≤ 6 by norm_num)) (by positivity : 0 ≤ b * (width x y ^ q * (9*(n:ℝ))^q))).trans_eq
  rw [nearCost,pow_add,pow_add,mul_pow,mul_pow]
  ring

lemma Ball.extend (h : Ball H u y p K) (G : Layout d) :
    Ball (D := D.pair G) (leftOp μ _ H) (tensorOp u (StarAlgHom.id ℂ (Op (G.V Λ))))
      y p K := fun n m => (h n m).extend G

lemma triangle (H A B : Op μ) : size H A ≤ size H B + size H (A-B) := by
  unfold size
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm]
  simpa only [add_sub_cancel] using norm_add_le (H*B-B*H) ((H*A-A*H)-(H*B-B*H))

end Gibbs.Axes
