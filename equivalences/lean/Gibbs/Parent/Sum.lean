import Gibbs.Parent.Local

/-! # Summing local constraints costs only the number of sites in the patch -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

def terms (Λ I : Region d) := Finset.univ.filter fun x : Λ => x.val ∈ I

lemma terms_card (Λ I : Region d) : (terms Λ I).card ≤ I.card := by
  apply card_le_card_of_injOn Subtype.val
  · intro x u
    exact (mem_filter.mp u).2
  intro x _ y _ e
  exact Subtype.ext e

lemma region_eq (G : Energy (Bits Λ)) (I : Region d) :
    region G I = ∑ x ∈ terms Λ I, termAt G x := by rw [region,terms,sum_filter]

lemma sum_terms (f : Λ → Op μ) (b : 0 ≤ C)
    (h : ∀ x ∈ terms Λ I, ‖f x‖ ≤ C) :
    ‖∑ x ∈ terms Λ I, f x‖ ≤ I.card * C := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (terms_card _ _)) b

theorem region_norm (h : G.mat = total Λ V) (k : RangeOn Λ V R)
    (g : Incident Λ V J) (j : 0 ≤ J) (I : Region d) :
    ‖region G I‖ ≤ I.card * bound d R J := by
  rw [region_eq]
  exact sum_terms _ (bound_nonneg _ _ _) fun x _ => termAt_norm h k g j x

lemma seed_cover (x : Λ) (p : x.val ∈ I) (n : ℕ) :
    hood Λ {x.val} n ⊆ hood Λ I n := by
  intro y hy
  obtain ⟨q,z,l,w⟩ := mem_hood.mp hy
  rw [mem_singleton.mp l] at w
  exact mem_hood.mpr ⟨q,x.val,p,w⟩

lemma approximate_sum (D : Layout d) (i : S ⊆ Λ) {α : Type} (X : Finset α)
    (f : α → Op (D.V Λ)) (_e : 0 ≤ C)
    (g : ∀ x ∈ X, ∃ A, Local D i A ∧ ‖A-f x‖ ≤ C) :
    ∃ A, Local D i A ∧ ‖A-∑ x ∈ X, f x‖ ≤ X.card * C := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨0,⟨0,map_zero _⟩,by simp⟩
  | @insert x X h ih =>
    obtain ⟨A,a,b⟩ := g x (mem_insert_self _ _)
    obtain ⟨B,c,k⟩ := ih (fun y p => g y (mem_insert_of_mem p))
    refine ⟨A+B,a.add c,?_⟩
    rw [sum_insert h,card_insert_of_notMem h,add_sub_add_comm,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add b k).trans_eq (by ring))

end Parent
end Gibbs
