import Gibbs.Double.Separation

/-! # One choice of constants for the two doubled estimates -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma both_cuts (b : Bounds F R J) (a k : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ H ∈ F,
    ∀ {I : Region d} (s r : ℕ), r ≤ k*s → I ⊆ H.sites → I.Nonempty → Small I (a*s) →
      cost H I R J s ≤ K * exp (-c*s) ∧
      cost H (I ∪ (H.sites \ hood H.sites I r)) R J s ≤ K * exp (-c*s) := by
  obtain ⟨K,c,p,t,w⟩ := window_decay d R b.nonneg (a+2*k)
  refine ⟨K,c,p,t,?_⟩
  intro H v I s r l i x z
  let U := I ∪ (H.sites \ hood H.sites I r)
  let Q := hood H.sites I (k*s)
  have u : U ⊆ H.sites := union_subset i sdiff_subset
  have y : H.sites \ U ⊆ Q := Subset.trans (complement_size i r) (hood_mono l)
  have a₁ : I ⊆ Q := sub_hood i
  have a₂ := small_card (small_fatten (t := k) z (Subset.refl Q)) (x.mono a₁)
  have m := b.incident H v
  constructor
  · exact w s s le_rfl _ ((card_le_card a₁).trans a₂) _ (cut_budget i m)
  · have o := w s s le_rfl _ ((card_le_card y).trans a₂) _ (cut_budget sdiff_subset m)
    rw [Contraction.outer_cut u] at o
    exact o

lemma sqrt_sum {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) : sqrt (x+y) ≤ sqrt x + sqrt y := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_sqrt a,sq_sqrt b,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]

lemma sqrt_error {L c : ℝ} (p : 0 ≤ δ) (t : 0 ≤ L) (s : ℕ) :
    sqrt (5*δ + L * exp (-c*s)) ≤ 3*sqrt δ + sqrt L * exp (-(c/2)*s) := by
  apply (sqrt_sum (by positivity) (by positivity)).trans
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_mul t,root_exp]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) le_rfl
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

lemma product_relax (i : I ⊆ H.sites) (w : product H i s δ) (k : δ ≤ ε) :
    product H i s ε := Within.relax w k

lemma insensitive_relax (i : I ⊆ H.sites) (w : insensitive H i s δ) (k : δ ≤ ε) :
    insensitive H i s ε := fun E => (w E).relax k

end Double
end Gibbs
