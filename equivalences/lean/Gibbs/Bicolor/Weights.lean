import Gibbs.Bicolor.SumRule

/-! # Activity bounds and factorization including an external test -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}

@[simp] lemma initial (Z : Code Λ) (p : ℝ) (f : F ∅ = 1) : weight Z p F ∅ = 1 := by
  simp only [weight,defects,mask,pick_nil,f,view_empty,card_empty,pow_zero,one_mul]

lemma weight_bound (Z : Code Λ) (n : 0 ≤ p) (h : 1 ≤ c)
    (a : ∀ T ⊆ Λ, ‖F T‖ ≤ c^T.card) :
    Bound (flagset Z) (p*c) (weight Z p F) := by
  intro U i
  have u : mask U ⊆ Λ := (split_sub i).2
  have r : (mask U).card ≤ U.card := by rw [count U]; omega
  rw [weight,norm_mul,norm_pow,Complex.norm_of_nonneg n,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg n _)
  exact (view_norm _ _ _).trans ((a _ u).trans (pow_le_pow_right₀ h r))

lemma mask_far (m : Separated loc R L U V) (r : R ≤ L) (l : k ≤ R) :
    Remote (Marked.space d k) (mask U) (mask V) :=
  fun _ i _ j t => far m r _ (pick_cell _ _ i) _ (pick_cell _ _ j)
    (Near.mono t l)

lemma product_weight (s : SplitAt Z k R L X Y) (l : k+k ≤ R) (r : R ≤ L)
    (i : U ⊆ flagset Z) (j : V ⊆ flagset Z) (m : Separated loc R L U V)
    (a : X ⊆ Λ) (b : Y ⊆ Λ) (h : Apart R X Y) (q : Avoids loc R L V X)
    (z : Avoids loc R L U Y)
    {G W : Region d → Op (Bits Λ)} (p : ℝ)
    (e : Supported (window Λ (cell U) X k) (G (mask U)))
    (f : Supported (window Λ (cell V) Y k) (W (mask V)))
    (w : F (mask (U ∪ V)) = G (mask U) * W (mask V)) :
    weight Z p F (U ∪ V) = weight Z p G U * weight Z p W V := by
  rw [weight,weight,weight,w,s.product l r i j m a b h q z e f,
    card_union_of_disjoint (flags_disjoint m r),pow_add,mul_mul_mul_comm]

lemma absent (U : Flags d) (R L : ℕ) : Avoids loc R L U ∅ := by
  rintro ⟨C,_,x,j,_⟩
  exact notMem_empty _ j

lemma splits (s : SplitAt Z k R L ∅ ∅) (l : k+k ≤ R) (r : R ≤ L)
    (v : ∀ T ⊆ Λ, Supported (hood Λ T k) (F T))
    (m : Factors (Marked.space d R) Λ F) (p : ℝ) :
    Splits loc R L (flagset Z) (weight Z p F) := by
  intro U i V j g
  have x := (split_sub i).2
  have y := (split_sub j).2
  refine product_weight s l r i j g (empty_subset _) (empty_subset _) (by simp [Apart])
    (absent _ _ _) (absent _ _ _) p
    ((v _ x).weaken (window_mask _ _ _ _)) ((v _ y).weaken (window_mask _ _ _ _)) ?_
  exact (congrArg F (pick_join true U V)).trans (m _ x _ y (mask_far g r le_rfl))


end Gibbs.Bicolor
