import Magnets.Barrier.Form

/-! # Total cost of changing local terms -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Normal
variable (g : Normal D c h R V₀ K ε r M)


def load (h : Site d → Op (Bits Λ)) (ω : State (Bits Λ)) (I : Region d) :=
  (I.card:ℝ) + avg ω (onsiteSum h I)

omit [Nonempty Λ] in
lemma load_eq (h : Site d → Op (Bits Λ)) (ω : State (Bits Λ)) (I : Region d) :
    load h ω I = ∑ i ∈ I, (1 + avg ω (h i)) := by
  simp [load,onsiteSum,avg_sum,sum_add_distrib]

include g

lemma total_bill (ω : State (Bits Λ)) (i : I ⊆ Q) :
    ∑ x ∈ I, (1+avg ω (onsiteSum h (patch Q r x))) ≤ M * load h ω (hood Q I r) := by
  rw [load_eq]
  refine le_trans ?_ (patch_sum g.space (fun i => 1+avg ω (h i))
    (fun j t => add_nonneg zero_le_one (avg_pos ω (g.pos _ t))) (I:=I))
  refine sum_le_sum fun x t => ?_
  rw [← load_eq,load]
  have a : 1 ≤ (patch Q r x).card := card_pos.mpr ⟨x,center (i t)⟩
  exact add_le_add (by exact_mod_cast a) le_rfl

lemma local_bill (t : x ∈ Q)
    (h' : avg σ (onsiteSum h (patch Q r x)) ≤ avg ω (onsiteSum h (patch Q r x))) :
    avg σ (R x) - avg ω (R x) ≤ 4*ε*(1+avg ω (onsiteSum h (patch Q r x))) := by
  have v := mul_le_mul_of_nonneg_left h' (mul_nonneg zero_le_two g.small)
  linarith only [v,(abs_le.mp (g.bill σ t)).2,(abs_le.mp (g.bill ω t)).1]

theorem change (i : I ⊆ Q)
    (same : ∀ x ∈ Q, x ∉ I → avg σ (R x) = avg ω (R x))
    (decrease : ∀ x ∈ Q, avg σ (h x) ≤ avg ω (h x)) :
    avg σ (onsiteSum R Q) - avg ω (onsiteSum R Q) ≤
      4*ε*M * load h ω (hood Q I r) := by
  rw [onsiteSum,avg_sum,avg_sum,←sum_sub_distrib,
    ←sum_subset i (fun x k p => sub_eq_zero.mpr (same x k p)),mul_assoc (4*ε)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.total_bill ω i)
    (mul_nonneg (by norm_num) g.small))
  rw [Finset.mul_sum]
  refine sum_le_sum fun x t => g.local_bill (i t) ?_
  rw [onsiteSum,avg_sum,avg_sum]
  exact sum_le_sum (fun y m => decrease y (patch_sub m))

lemma comparison (ω σ : State (Bits Λ)) (i : I ⊆ Q)
    (j : Joined (c.blocks I) ρ ω σ) :
    avg ω (onsiteSum h Q) - avg σ (onsiteSum h Q) ≤
      ω.entropy D.gibbs + (σ.negEntropy-ω.negEntropy) +
      (avg σ (reference c K) - avg ω (reference c K)) +
      (avg σ (onsiteSum R Q) - avg ω (onsiteSum R Q)) := by
  have k := trial ω σ D
  change avg ω D.mat - avg σ D.mat ≤ _ at k
  rw [g.eq] at k
  simp only [avg_add,g.fixed i j] at k
  linarith

end Normal
end Chiral
end Magnets
