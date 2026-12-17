import Magnets.Coins.Average

/-! # Marginals, independence and monotone couplings on finite edge sets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

lemma expect_split (p : ℝ) (k : L ⊆ K) (f : Finset α → ℝ) :
    expect p K f = expect p L (fun F => expect p (K \ L) (fun G => f (F ∪ G))) := by
  rw [← expect_union sdiff_disjoint.symm,union_sdiff_of_subset k]

lemma inter_split (f : F ⊆ L) (g : G ⊆ K \ L) :
    (F ∪ G) ∩ L = F ∧ (F ∪ G) \ L = G := by
  constructor
  · ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun r => (mem_sdiff.mp (g r)).2 h.2),
      fun h => ⟨.inl h,f h⟩⟩
  apply Finset.ext
  intro i
  rw [Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left (fun r => h.2 (f r)),fun h => ⟨.inr h,(mem_sdiff.mp (g h)).2⟩⟩

lemma expect_restrict (p : ℝ) (k : L ⊆ K) (f : Finset α → ℝ) :
    expect p K (fun F => f (F ∩ L)) = expect p L f := by
  rw [expect_split p k]
  refine expect_congr _ fun F h => ?_
  exact (expect_congr p (fun G m => congrArg f (inter_split h m).1)).trans
    (expect_const _ _ _)

lemma expect_indep (p : ℝ) (k : L ⊆ K) (f g : Finset α → ℝ) :
    expect p K (fun F => f (F ∩ L) * g (F \ L)) = expect p L f * expect p (K \ L) g := by
  rw [expect_split p k,← expect_right]
  refine expect_congr _ fun F h => ?_
  rw [← expect_scale]
  exact expect_congr p fun G m => by rw [(inter_split h m).1,(inter_split h m).2]

lemma expect_compare (v : p ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ F ⊆ K, ∀ G ⊆ L, F ∩ L ⊆ G → f F ≤ g G) :
    expect p K f ≤ expect p L g := by
  rw [←expect_restrict p (subset_union_left : K ⊆ K ∪ L),
    ← expect_restrict p (subset_union_right : L ⊆ K ∪ L)]
  exact expect_le v fun F _ => k _ inter_subset_right _ inter_subset_right
    (fun _ h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩)

lemma expect_monotone (v : p ∈ Set.Icc (0:ℝ) 1) (w : q ∈ Set.Icc (0:ℝ) 1)
    (h : p ≤ q) (b : ∀ F ⊆ K, ∀ G ⊆ K, F ⊆ G → f F ≤ f G) :
    expect p K f ≤ expect q K f := by
  induction K using Finset.induction_on generalizing f with
  | empty => rw [expect_empty,expect_empty]
  | @insert i K m ih =>
    have o := subset_insert i K
    have y := ih (f:=f) (fun F a G c => b F (a.trans o) G (c.trans o))
    have z := ih (f:=fun F => f (insert i F)) (fun F a G c r =>
      b _ (insert_subset_insert i a) _ (insert_subset_insert i c) (insert_subset_insert i r))
    have l : expect q K f ≤ expect q K (fun F => f (insert i F)) :=
      expect_le w fun F a => b F (a.trans o) _ (insert_subset_insert i a) (subset_insert _ _)
    rw [expect_insert m,expect_insert m]
    apply (add_le_add (mul_le_mul_of_nonneg_left y (sub_nonneg.mpr v.2))
      (mul_le_mul_of_nonneg_left z v.1)).trans
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l)]

end Magnets
