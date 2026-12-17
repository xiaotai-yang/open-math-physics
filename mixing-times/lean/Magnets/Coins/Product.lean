import Magnets.Coins.Project

/-! # Independent tests of disjoint sets of coins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {l : ι → Finset α}

lemma expect_product (p : ℝ) (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j))
    (f : ι → Finset α → ℝ) :
    expect p K (fun F => ∏ i ∈ s, f i (F ∩ l i)) = ∏ i ∈ s, expect p (l i) (f i) := by
  induction s using Finset.induction_on generalizing K with
  | empty => simp only [prod_empty,expect_const]
  | @insert i s h ih =>
    have b : l i ⊆ K := k i (mem_insert_self _ _)
    have a : ∀ j ∈ s, Disjoint (l j) (l i) :=
      fun j m => v _ (mem_insert_of_mem m) _ (mem_insert_self _ _) (ne_of_mem_of_not_mem m h)
    have r : ∀ j ∈ s, l j ⊆ K \ l i :=
      fun j m => subset_sdiff.mpr ⟨k j (mem_insert_of_mem m),a _ m⟩
    have w (F : Finset α) :
        (∏ j ∈ s, f j (F ∩ l j)) = ∏ j ∈ s, f j (F \ l i ∩ l j) := by
      refine prod_congr rfl fun j m => congrArg (f j) ?_
      ext x
      rw [mem_inter,mem_inter,Finset.mem_sdiff]
      exact ⟨fun z => ⟨⟨z.1,disjoint_left.mp (a _ m) z.2⟩,z.2⟩,fun z => ⟨z.1.1,z.2⟩⟩
    simp only [prod_insert h]
    rw [←ih r (fun a ha b hb => v a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)),
      ←expect_indep p b]
    exact expect_congr _ fun F _ => congrArg (_ * ·) (w F)

lemma all_drawn (p : ℝ) (K : Finset α) :
    expect p K (fun F => if F = K then 1 else 0) = p^K.card := by
  simp [expect,mass]

lemma independent_misses {a : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j))
    {f : ι → Finset α → ℝ}
    (m : ∀ i ∈ s, ∀ F ⊆ l i, 0 ≤ f i F)
    (w : ∀ i ∈ s, expect p (l i) (f i) ≤ 1-a) :
    expect p K (fun F => ∏ i ∈ s, f i (F ∩ l i)) ≤ exp (-(s.card:ℝ)*a) := by
  rw [expect_product p k v,neg_mul,←mul_neg,exp_nat_mul,←prod_const]
  exact prod_le_prod (fun i t => (expect_const p (l i) 0).symm.trans_le
    (expect_le h (m i t))) (fun i t => (w i t).trans (by linarith [add_one_le_exp (-a)]))

end Magnets
