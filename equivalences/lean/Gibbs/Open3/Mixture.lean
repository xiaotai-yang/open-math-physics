import Gibbs.Open3.ConditionChange

/-! # The positive mixture of conditional laws -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

variable {x' : ℂ}

def gain (H : Bath Λ) (M : Sensor Λ) (U : ListOf d) :=
  ‖H.cost U‖ * (‖H.small M U‖ / ‖H.small M ∅‖)

lemma gain_nonneg (H : Bath Λ) (M : Sensor Λ) (U : ListOf d) : 0 ≤ H.gain M U :=
  mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (norm_nonneg _))

lemma RealLaw.gain_empty (h : RealLaw H M) : H.gain M ∅ = 1 := by
  rw [gain,cost_empty,norm_one,one_mul,div_self (norm_ne_zero_iff.mpr (h.ne _))]

lemma RealLaw.normalizes (h : RealLaw H M) : 1 ≤ Dilute.Z (H.gain M) H.objects := by
  rw [← h.gain_empty]
  exact single_le_sum (f := H.gain M) (fun _ _ => gain_nonneg H M _) (mem_powerset.mpr (empty_subset H.objects))

lemma RealLaw.small_bright (h : RealLaw H M) (U : ListOf d) : Bright (H.small M U) := by
  rw [h.small]
  exact Bright.real (h.pos _).le

lemma RealLaw.cost_scale (h : RealLaw H M) (U : ListOf d) :
    (H.gain M U : ℂ) * H.small M ∅ = H.cost U * H.small M U := by
  rw [gain,Complex.ofReal_mul,Complex.ofReal_div,h.cost,h.small_bright U,h.small_bright ∅,
    mul_assoc,div_mul_cancel₀ _ (h.ne _)]

lemma RealLaw.sum_cost (h : RealLaw H M) :
    ((Dilute.Z (H.gain M) H.objects : ℝ) : ℂ) * H.small M ∅ = H.sum M := by
  rw [Dilute.Z,Complex.ofReal_sum,sum_mul,sum]
  exact sum_congr rfl fun _ _ => h.cost_scale _

lemma RealLaw.sum_test (h : RealLaw H M) (N : Sensor Λ) :
    Dilute.Z (Signed.observable (H.gain M) (H.mean M N)) H.objects * H.small M ∅ =
      H.sum N := by
  rw [Dilute.Z,sum_mul,sum]
  refine sum_congr rfl fun U _ => ?_
  rw [Signed.observable,mul_assoc,h.cost_scale,mean,mul_left_comm,div_mul_cancel₀ _ (h.ne _)]

lemma RealLaw.evaluates (h : RealLaw H M) (v : H.sum N = x' * H.sum M) :
    Signed.Evaluates H.objects (H.gain M) (H.mean M N) x' := by
  apply mul_right_cancel₀ (h.ne ∅)
  rw [h.sum_test,mul_assoc,h.sum_cost,v]

lemma RealLaw.eval_raw (h : RealLaw H M) (u : Complete H.code 50 120)
    (i : Disjoint H.code.cells H.paths) (j : H.paths ⊆ Λ) (v : H.raw N = x' * H.raw M) :
    Signed.Evaluates H.objects (H.gain M) (H.mean M N) x' := by
  have k : (H.discount : ℂ) ≠ 1 :=
    fun e => h.lt.ne (by exact_mod_cast e)
  rw [H.formula u i j k,H.formula u i j k,mul_left_comm x'] at v
  exact h.evaluates (mul_left_cancel₀ (H.scale_ne k) v)

end Bath
end Gibbs.Open3
