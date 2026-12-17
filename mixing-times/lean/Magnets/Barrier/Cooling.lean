import Magnets.Barrier.Bill

/-! # Resetting selected blocks to their local ground space -/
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


omit [Nonempty Λ] in
lemma avg_unit (ρ : State (Bits Λ)) (h : ‖A‖ ≤ 1) : |avg ρ A| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans ((ρ.mean_bound A).trans h)

lemma avg_reference (c : Cells Λ Q) (K : ℝ) (ω : State (Bits Λ)) :
    avg ω (reference c K) = -K * ∑ e ∈ axial Q, avg ω (c.pair e) := by
  rw [reference,←Complex.ofReal_neg,avg_scale,avg_sum]

include g

lemma reset_reference (i : I ⊆ Q) (j : Joined (c.blocks I) ρ ω σ) :
    avg σ (reference c K)-avg ω (reference c K) ≤ 2*K*M*I.card := by
  have r (e) (k : e ∈ axial Q) (u : e ∉ crossEdges (axial Q) I) :
      avg ω (c.pair e) - avg σ (c.pair e) = 0 := by
    have a : Disjoint I (ends e) := by_contra fun m => u (mem_filter.mpr ⟨k,m⟩)
    rw [c.unaltered i a.symm (axial_internal _ _ k) j (c.pair_support k),sub_self]
  rw [avg_reference,avg_reference,neg_mul,neg_mul,neg_sub_neg,←mul_sub,←sum_sub_distrib,
    ←sum_subset (filter_subset _ _) r]
  have y := sum_le_card_nsmul (crossEdges (axial Q) I)
    (fun e => avg ω (c.pair e)-avg σ (c.pair e)) 2 (fun e _ =>
      by linarith [(abs_le.mp (avg_unit ω (c.pair_norm e))).2,
        (abs_le.mp (avg_unit σ (c.pair_norm e))).1])
  rw [nsmul_eq_mul] at y
  refine le_trans (mul_le_mul_of_nonneg_left y g.hot) ?_
  have d : ((crossEdges (axial Q) I).card:ℝ) ≤ I.card*(M:ℝ) := by
    exact_mod_cast g.space.edges (axial_short Q) I
  linarith only [mul_le_mul_of_nonneg_left d g.hot]

lemma reset_bill (i : I ⊆ Q) (j : Joined (c.blocks I) ρ ω σ)
    (p : ∀ x ∈ Q, avg ρ (h x) = 0) :
    avg ω (onsiteSum h Q)-avg σ (onsiteSum h Q) = avg ω (onsiteSum h I) ∧
    avg σ (onsiteSum R Q)-avg ω (onsiteSum R Q) ≤
      4*ε*M * load h ω (hood Q (hood Q I r) r) := by
  have a (x) (k : x ∈ I) : avg σ (h x) = 0 := by
    rw [←p x (i k),avg,avg,j.inside ((g.local_support (i k)).weaken (c.of_mem k))]
  have b (x) (k : x ∈ Q) (u : x ∉ I) : avg σ (h x) = avg ω (h x) := by
    rw [avg,avg,j.outside ((g.local_support k).weaken (c.away i k u))]
  constructor
  · rw [onsiteSum,onsiteSum,avg_sum,avg_sum,avg_sum,←sum_sub_distrib,
      ←sum_subset i (fun x k u => sub_eq_zero.mpr (b x k u).symm)]
    exact sum_congr rfl fun x k => by rw [a x k,sub_zero]
  apply g.change hood_sub
  · exact fun x k m => c.unaltered i (misses_patch m k) patch_sub j (g.residual _ k)
  intro x t
  by_cases y : x ∈ I
  · rw [a x y]
    exact avg_pos _ (g.pos x t)
  exact (b x t y).le

end Normal
end Chiral
end Magnets
