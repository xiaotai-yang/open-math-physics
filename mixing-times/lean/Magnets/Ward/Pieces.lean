import Magnets.Ward.Local

/-!
# Counting the sites charged by a nested commutator

The budget at level k charges each piece separately for its support
size to the k-th power. A commutator spends one level.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}


def cost (S : Region 2) := 1 + (S.card:ℝ)

lemma cost_one (S : Region 2) : 1 ≤ cost S :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma cost_nonneg (S : Region 2) : 0 ≤ cost S := zero_le_one.trans (cost_one _)

lemma union_cost (S T : Region 2) : cost (S ∪ T) ≤ cost S * cost T := by
  have e : ((S ∪ T).card:ℝ) ≤ S.card + (T.card:ℝ) := by exact_mod_cast card_union_le S T
  unfold cost
  linarith only [e,show 0 ≤ (S.card:ℝ)*T.card by positivity]

def Probe (k : ℕ) (D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)) :=
  ∀ (A : Op (Bits Λ)) (S : Region 2), Supported S A → ‖D A‖ ≤ cost S ^ k * ‖A‖

def Pieces (k : ℕ) (u : ℝ) (A : Op (Bits Λ)) :=
  ∀ D, Probe k D → ‖D A‖ ≤ u

def Power (u : ℝ) (A : Op (Bits Λ)) :=
  ∀ k : ℕ, k ≤ 2 → ∀ D, Probe k D → ∀ (B : Op (Bits Λ)) (S : Region 2),
    Supported S B → ‖D (A ◃ₘ B)‖ ≤ u*(cost S ^ (k+1)*‖B‖)

lemma Pieces.norm (p : Pieces n u A) : ‖A‖ ≤ u :=
  p LinearMap.id (fun B S _ =>
    le_mul_of_one_le_left (norm_nonneg B) (one_le_pow₀ (cost_one S)))

lemma Pieces.relax (p : Pieces n u A) (h : u ≤ v) : Pieces n v A :=
  fun D t => (p D t).trans h

def ad (A : Op (Bits Λ)) : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ) where
  toFun B := A ◃ₘ B
  map_add' B C := turn_addR A B C
  map_smul' z B := turn_smulR A B z

lemma Power.pieces (p : Power u A) (i : 0 < u) (k : n ≤ 2) (q : Pieces (n+1) v B) :
    Pieces n (u*v) (A ◃ₘ B) := by
  intro D h
  let E := ((u:ℂ)⁻¹) • D.comp (ad A)
  have e : Probe (n+1) E := by
    intro C S s
    change ‖(u:ℂ)⁻¹ • D (A ◃ₘ C)‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_real,norm_of_nonneg i.le,inv_mul_le_iff₀ i]
    exact p n k D h C S s
  have a : ‖(u:ℂ)⁻¹ • D (A ◃ₘ B)‖ ≤ v := q E e
  rwa [norm_smul,norm_inv,Complex.norm_real,norm_of_nonneg i.le,inv_mul_le_iff₀ i] at a

lemma Power.spin_bound (Λ : Region 2) (a : Axis) (i : 0 ≤ u) (p : ∀ x, ‖f x‖ ≤ u) :
    Power u (spin Λ a f) := by
  intro k _ D w B S t
  refine (w _ _ (t.rotate _ _)).trans ?_
  have h := local_turn t a i (fun x _ => p x)
  calc
    _ ≤ cost S ^ k * (cost S * u * ‖B‖) := by
      have m : (S.card:ℝ) ≤ cost S := le_add_of_nonneg_left zero_le_one
      have n := cost_nonneg S
      exact mul_le_mul_of_nonneg_left (h.trans (by gcongr)) (by positivity)
    _ = _ := by ring

lemma power_triple {a b c : ℝ} (p : Power a A) (q : Power b B) (r : Power c C)
    (i : 0 < a) (j : 0 < b) (k : 0 < c) (m : Pieces 3 u P) :
    ‖A ◃ₘ B ◃ₘ C ◃ₘ P‖ ≤ a*(b*(c*u)) :=
  (p.pieces i (by decide : 0 ≤ 2) (q.pieces j (by decide) (r.pieces k (by decide) m))).norm

end Magnets.Ward
