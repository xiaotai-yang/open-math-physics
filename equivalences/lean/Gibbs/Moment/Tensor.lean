import Gibbs.Moment.Product

/-! # Sums and spectator systems preserve localization -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Moment
open Register Purity Alignment Double Remote Direct Sandwich

variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {A B U V : Op (D.V Λ)} {a b c C ε δ : ℝ}


lemma left (G : Layout d) (h : Tiny D x p a A) :
    Tiny (D.pair G) x p a (leftOp _ (G.V Λ) A) := by
  refine ⟨(embed_norm _ _).trans h.1,fun r i => ?_⟩
  obtain ⟨Z,z,t⟩ := h.2 r i
  refine ⟨_,z.left G,?_⟩
  erw [←map_sub]
  exact (mul_le_mul_of_nonneg_right (embed_norm _ _)
    (by positivity : 0 ≤ (r:ℝ)^p)).trans t

lemma right (G : Layout d) (h : Tiny D x p a A) :
    Tiny (G.pair D) x p a (rightOp (G.V Λ) _ A) := by
  refine ⟨(embed_norm _ _).trans h.1,fun r i => ?_⟩
  obtain ⟨Z,z,t⟩ := h.2 r i
  refine ⟨_,z.right G,?_⟩
  erw [←map_sub]
  exact (mul_le_mul_of_nonneg_right (embed_norm _ _)
    (by positivity : 0 ≤ (r:ℝ)^p)).trans t

lemma sum {ι : Type} {X : Finset ι} {f : ι → Op (D.V Λ)} {c : ι → ℝ}
    (h : ∀ i ∈ X, Tiny D x p (c i) (f i)) :
    Tiny D x p (∑ i ∈ X, c i) (∑ i ∈ X, f i) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero _ _ _ _
  | @insert v X k ih =>
    rw [sum_insert k,sum_insert k]
    exact add (h v (mem_insert_self _ _)) (ih fun i l => h i (mem_insert_of_mem l))

lemma const_sum {ι : Type} {X : Finset ι} {f : ι → Op (D.V Λ)}
    (h : ∀ i ∈ X, Tiny D x p a (f i)) :
    Tiny D x p (X.card*a) (∑ i ∈ X, f i) := by
  have e := sum (c:=fun _ => a) h
  rwa [sum_const,nsmul_eq_mul] at e

end Gibbs.Moment
