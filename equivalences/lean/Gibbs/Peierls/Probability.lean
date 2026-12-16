import Gibbs.Peierls.Weights

/-!
# Low-temperature order on the bottom row

The state space may contain any other spins. We only require the ability
to flip any prescribed subset of the square by a permutation.
-/
noncomputable section
namespace Gibbs.Peierls
open Finset Real
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {i : Index n}

def weight (σ : Spins n) : ℝ := q ^ (walls σ).card

lemma weight_pos (σ : Spins n) : 0 < weight σ := pow_pos q_pos _

lemma weight_eq (σ : Spins n) :
    weight σ = exp (-(cost * (walls σ).card)) := by
  rw [weight,q_eq,← exp_nat_mul,mul_neg,mul_comm]

def FlipSymmetry (readout : Ω → Spins n) :=
  ∀ τ : Spins n, ∃ f : Ω ≃ Ω, ∀ ω, readout (f ω) = toggle (readout ω) τ

variable {readout : Ω → Spins n} {C : Finset (Bond n)}
def fee (C : Finset (Bond n)) (σ : Spins n) : ℝ :=
  if C ⊆ walls σ then weight σ else 0

lemma fee_nonneg (C : Finset (Bond n)) (σ : Spins n) : 0 ≤ fee C σ := by
  unfold fee
  split
  · exact (weight_pos _).le
  · exact le_rfl

lemma flip_fee (σ τ : Spins n) :
    fee (walls τ) σ ≤ q^(walls τ).card * weight (toggle σ τ) := by
  unfold fee
  split
  next u =>
    rw [weight,weight,walls_toggle u,mul_comm,← pow_add,card_sdiff_add_card_eq_card u]
  next =>
    exact mul_nonneg (pow_nonneg q_pos.le _) (weight_pos _).le

lemma sum_fee (p : FlipSymmetry readout) (h : Critical i C) :
    ∑ ω, fee C (readout ω) ≤ q^C.card * ∑ ω, weight (readout ω) := by
  obtain ⟨τ,_,rfl⟩ := h.1
  obtain ⟨f,e⟩ := p τ
  refine (sum_le_sum fun ω _ => flip_fee (readout ω) τ).trans ?_
  rw [← mul_sum]
  simp_rw [← e]
  exact (congrArg (fun r => q^(walls τ).card * r)
    (f.sum_comp (fun ω => weight (readout ω)))).le

def disagree (i : Index n) (σ : Spins n) : ℝ :=
  if σ (0,0) = σ (i,0) then 0 else weight σ

theorem peierls (p : FlipSymmetry readout) (i : Index n) :
    ∑ ω, disagree i (readout ω) ≤ (1/64) * ∑ ω, weight (readout ω) := by
  classical
  let A := univ.filter (Critical i)
  have a : ∀ C ∈ A, Critical i C := fun _ hc => (mem_filter.mp hc).2
  have point (σ : Spins n) : disagree i σ ≤ ∑ C ∈ A, fee C σ := by
    by_cases h : σ (0,0) = σ (i,0)
    · rw [disagree,if_pos h]
      exact sum_nonneg fun C _ => fee_nonneg C σ
    obtain ⟨C,t,r⟩ := critical_subset (show Separates i σ from h)
    have m : C ∈ A := mem_filter.mpr ⟨mem_univ _,t⟩
    rw [disagree,if_neg h,show weight σ = fee C σ by rw [fee,if_pos r]]
    exact single_le_sum (fun D _ => fee_nonneg D σ) m
  refine (sum_le_sum fun ω _ => point (readout ω)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun C u => sum_fee p (a C u)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (total_price a) (sum_nonneg fun _ _ => (weight_pos _).le)

end Gibbs.Peierls
