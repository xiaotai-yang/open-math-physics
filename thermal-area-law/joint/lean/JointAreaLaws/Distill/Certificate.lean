import JointAreaLaws.Distill.Pointwise

/-! Conditions on a single copy that certify a positive mean.
A deterministic choice of the pairing suffices for all block lengths. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Slots
open Matches

theorem constants {k m d p g : ℝ} (hk : 0 < k)
    (hm : 1-m ≤ 1/10000000000) (hd : d ≤ k/10000000000) (hp : p ≤ k^2/10000000000)
    (h : k^2 / 4 * m - 2097153 * k * d - 1048576 * p ≤ g + 2097152*k^2*(1-m)) :
    k * (k*(6/25)) < g := by
  have hh := mul_le_mul_of_nonneg_left hm (sq_nonneg k)
  linarith [mul_le_mul_of_nonneg_left hd hk.le,sq_pos_of_pos hk]

variable {H C J W A B X : Type} [DecidableEq H] [Inhabited H] [Fintype H]
  [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] [AddCommGroup J]
  [Fintype W] [Fintype A] [Fintype B] [Fintype X]
  {S T : Finset H} {a : W × (H → C) ↪ A × B} (M : Mix A B X)

def accepted (a : W × (H → C) ↪ A × B) := ∑ i,M.p i * mass (M.ket i ∘ a)
def missed (a : W × (H → C) ↪ A × B) (S T : Finset H) :=
  ∑ i,M.p i * deficits S T (M.ket i ∘ a)
def billed (a : W × (H → C) ↪ A × B) (S T : Finset H) :=
  ∑ i,M.p i * price S T (M.ket i ∘ a)

theorem certificate (r : C ≃ J × B2) (h : Layout S T a)
    (hS : S.card ≤ Fintype.card J) (hT : T.card ≤ Fintype.card J)
    (hm : 1-accepted M a ≤ 1/10000000000)
    (hd : missed M a S T ≤ Fintype.card J / (10000000000:ℝ))
    (hp : billed M a S T ≤ (Fintype.card J:ℝ)^2/10000000000) :
    ∃ t, (Fintype.card J:ℝ) * (6/25) < (decoder S T a (slide r t)).mean M := by
  have h₁ := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (average_gain S T r h (M.ket i) hS hT) (M.pos i))
  let k := (Fintype.card J:ℝ)
  let G t := decoder S T a (slide r t)
  have hg : ∑ i,M.p i * (∑ t,(G t).gain (M.ket i)) = ∑ t,(G t).mean M := by
    simp only [Decoder.mean_eq,mul_sum];rw [sum_comm]
  have he (v : X → ℝ) (c : ℝ) : ∑ i, M.p i * (c*v i) = c * ∑ i,M.p i*v i := by
    rw [mul_sum];exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h₂ : k^2/4 * accepted M a - 2097153*k * missed M a S T - 1048576 * billed M a S T ≤
      (∑ t,(G t).mean M) + 2097152*k^2*(1-accepted M a) := by
    simp only [mul_sub (M.p _),mul_add (M.p _),sum_add_distrib,sum_sub_distrib,M.norm] at h₁
    rw [← hg,accepted,missed,billed,← he,← he,← he,mul_sub,mul_one,← he]
    simp only [mul_sub (2097152*(Fintype.card J:ℝ)^2),mul_one,mul_sub (M.p _),
      sum_sub_distrib,← sum_mul,M.total,one_mul] at h₁
    exact h₁
  have ht := constants (by positivity) hm hd hp h₂
  by_contra! hno
  have hl := sum_le_sum (s := univ) (fun t _ => hno t)
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  exact ht.not_ge hl

end Slots
end JointAreaLaws.Distill
