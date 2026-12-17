import Magnets.Current.Count

/-! # Summable eighth moments for all the local pieces -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}

def Affordable (R : ℕ) (L α K : ℝ) :=
  ∀ n : ℕ, ∑ k ∈ range n,
    vol 4 (2*(R+k)) * (1+vol 2 (R+k))^8 * (2*L * exp (-α*k)) ≤ K

structure Layers (p : Isotropic D R J E j) (L α K : ℝ) where
  large : 1000 ≤ K
  pos : 0 < L
  rate : 0 < α
  budget : Affordable R L α K
  series : ∀ e : E, Shell (p.filtered e) e.val.1 R L α

theorem layers (R : ℕ) (j₀ : 0 ≤ J) :
    ∃ L α K : ℝ, 0 < L ∧ 0 < α ∧ 1000 ≤ K ∧
      ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
      (p : Isotropic D R J E j), Nonempty (Layers p L α K) := by
  obtain ⟨L,α,l,g,b⟩ := local_bonds R j₀
  obtain ⟨K,q,w⟩ := weighted_sum R l g
  exact ⟨L,α,K,l,g,q,fun p => ⟨⟨q,l,g,w,fun e => Classical.choice (b p e)⟩⟩⟩

namespace Layers
variable (G : Layers p L α K) (i : S ⊆ Λ)

def item (t : ℕ × E) := (G.series t.2).term i t.2.val.2 (p.short _ t.2.property) t.1

lemma fee (k : ℕ) (e : E) :
    (G.item i (k,e)).fee = (1+vol 2 (R+k))^8 * (2*L * exp (-α*k)) := by
  change cost (ball e.val.1 (R+k))^8 * (2*L * exp (-α*k)) = _
  rw [cost,ball_card,vol_cast]

lemma pay (W : Finset E) (U : Region 2) (k : ℕ) :
    ∑ e ∈ W, (if Disjoint (G.item i (k,e)).sites U then 0 else (G.item i (k,e)).fee) ≤
    vol 4 (2*(R+k)) * (1+vol 2 (R+k))^8 * (2*L * exp (-α*k)) * U.card := by
  let y := (1+vol 2 (R+k))^8 * (2*L * exp (-α*k))
  have d (e : E) : (if Disjoint (G.item i (k,e)).sites U then 0 else (G.item i (k,e)).fee)
      = if ¬ Disjoint (ball e.val.1 (R+k)) U then y else 0 := by
    rw [G.fee,ite_not];rfl
  have l := G.pos
  have c := vol_pos 2 (R+k)
  simp only [d,← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (near_bonds p.short W U k)
    (by unfold y;positivity : 0 ≤ y)).trans_eq (by unfold y;ring)

lemma spend (W : Finset E) (n : ℕ) (U : Region 2) :
    ∑ t ∈ range n ×ˢ W,
      (if Disjoint (G.item i t).sites U then 0 else (G.item i t).fee) ≤ K*U.card := by
  rw [sum_product]
  apply (sum_le_sum fun k _ => G.pay i W U k).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (G.budget n) (Nat.cast_nonneg _)

end Layers
end Magnets.Ward
