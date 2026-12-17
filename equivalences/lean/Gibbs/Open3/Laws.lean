import Gibbs.Open3.Signed
import Gibbs.Open3.Shadow
import Gibbs.Open3.Cone

/-! # Conditional laws and normalized observations -/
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

def Dominates (M N : Sensor Λ) := ∀ A ⊆ Λ, ∀ s, ‖N A s‖ ≤ ‖M A s‖

structure RealLaw (H : Bath Λ) (M : Sensor Λ) : Prop where
  check : ∀ x, Bright (H.price x)
  discount : 0 ≤ H.discount
  lt : H.discount < 1
  field : H.field = H.discount
  mask : ∀ A ⊆ Λ, ∀ s, Bright (M A s)
  unit : ∀ s, M ∅ s = 1

def mass (H : Bath Λ) (M : Sensor Λ) (U : ListOf d) (A : Flags d) := ‖H.kernel M U A‖
def totalMass (H : Bath Λ) (M : Sensor Λ) (U : ListOf d) :=
  Dilute.Z (H.mass M U) (flags Λ)

def mean (H : Bath Λ) (M N : Sensor Λ) (U : ListOf d) :=
  H.small N U / H.small M U

lemma positive (H : Bath Λ) (M : Sensor Λ) (U : ListOf d) :
    Dilute.Positive (flags Λ) (H.mass M U) := fun _ _ => norm_nonneg _

lemma RealLaw.fee (h : RealLaw H M) :
    Bright (Open3.fee H.code 50 120 H.n (H.free U) H.price F) := by
  unfold Open3.fee
  split
  · exact Bright.prod fun _ _ => h.check _
  exact Bright.zero

lemma RealLaw.cost (h : RealLaw H M) (U : ListOf d) : Bright (H.cost U) := by
  rw [Bath.cost]
  split
  · exact Bright.prod fun _ _ => h.check _
  exact Bright.zero

lemma RealLaw.value (h : RealLaw H M) (i : A ⊆ flags Λ) (U : ListOf d) (s : Bits Λ) :
    Bright ((H.profile U).value (shifted M (H.bits U)) A s) := by
  apply Bright.mul (h.mask _ (mask_sub.trans (flags_in i)) _)
  apply Bright.prod
  intro x _
  change Bright (marked H.discount H.field (s ⊻ H.bits U) x)
  rw [h.field]
  exact mark_positive h.discount h.lt _ _

lemma RealLaw.bright (h : RealLaw H M) (i : A ⊆ flags Λ) (U : ListOf d) :
    Bright (H.kernel M U A) :=
  h.fee.mul (Bright.average (h.value i U))

lemma RealLaw.cx (h : RealLaw H M) (i : A ⊆ flags Λ) (U : ListOf d) :
    Dilute.cx (H.mass M U) A = H.kernel M U A := h.bright i U

lemma RealLaw.dom (h : RealLaw H M) (b : Dominates M N) (U : ListOf d) :
    Dom (flags Λ) (H.kernel N U) (H.mass M U) := by
  intro A i
  rw [mass,kernel,kernel,Profile.weight,Profile.weight,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Bright.avg_dom (h.value i U)
  intro s
  rw [Profile.value,Profile.value,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (b _ (mask_sub.trans (flags_in i)) _) (norm_nonneg _)

lemma RealLaw.total (h : RealLaw H M) (U : ListOf d) : 1 ≤ H.totalMass M U := by
  have i := mem_powerset.mpr (empty_subset (flags Λ))
  have k := single_le_sum (f := H.mass M U) (fun _ _ => norm_nonneg _) i
  rwa [mass,H.unit _ _ h.unit,norm_one] at k

lemma RealLaw.pos (h : RealLaw H M) (U : ListOf d) : 0 < H.totalMass M U :=
  zero_lt_one.trans_le (h.total U)

lemma RealLaw.small (h : RealLaw H M) (U : ListOf d) : H.small M U = (H.totalMass M U : ℂ) :=
  Bright.sum_eq (fun _ i => h.bright (mem_powerset.mp i) U)

lemma RealLaw.ne (h : RealLaw H M) (U : ListOf d) : H.small M U ≠ 0 := by
  rw [h.small]
  exact Complex.ofReal_ne_zero.mpr (h.pos _).ne'

lemma RealLaw.eval (h : RealLaw H M) (N : Sensor Λ) (U : ListOf d) :
    Dilute.Z (H.kernel N U) (flags Λ) = H.mean M N U * (H.totalMass M U : ℂ) := by
  rw [mean,← h.small,div_mul_cancel₀ _ (h.ne _)]
  rfl

lemma RealLaw.mean_bound (h : RealLaw H M) (b : Dominates M N) (U : ListOf d) :
    ‖H.mean M N U‖ ≤ 1 := by
  rw [mean,norm_div,div_le_one (norm_pos_iff.mpr (h.ne _))]
  exact Bright.dom (fun _ i => h.bright (mem_powerset.mp i) U)
    (fun _ i => h.dom b U _ (mem_powerset.mp i))

lemma RealLaw.bounded (h : RealLaw H M) (b : Dominates M N) :
    Signed.Bounded H.objects (H.mean M N) := fun _ _ => h.mean_bound b _

lemma mass_bound (v : Bound (flags Λ) q (H.kernel M U)) :
    Bound (flags Λ) q (H.mass M U) := by
  intro A i
  rw [mass,Real.norm_of_nonneg (norm_nonneg _)]
  exact v _ i

end Bath
end Gibbs.Open3
