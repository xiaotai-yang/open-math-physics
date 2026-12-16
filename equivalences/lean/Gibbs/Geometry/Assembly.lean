import Gibbs.Geometry.Interactions

/-!
# Interaction tables assembled from a finite list

Labels may share the same assigned support and operators may be identity
on some of their assigned sites. Exterior restriction is by that support.
-/
noncomputable section
open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs
namespace Assembly
variable {α : Type*} [Fintype α] {d : ℕ}

def single (X : Region d) (A : Op (Bits X)) : Interaction d := Pi.single X A

variable {Λ X Y : Region d}

@[simp] lemma at_support (A : Op (Bits X)) : single X A X = A := Pi.single_eq_same _ _
lemma away (h : Y ≠ X) (A : Op (Bits X)) : single X A Y = 0 := Pi.single_eq_of_ne (M := fun Z : Region d => Op (Bits Z)) h A

lemma inside (u : X ⊆ Λ) (n : X.Nonempty) (A : Op (Bits X)) :
    total Λ (single X A) = localOp u A := by
  rw [total,sum_eq_single_of_mem X (mem_supports.mpr ⟨n,u⟩),term_eq u,at_support]
  intro Y hY v
  rw [term_eq (mem_supports.mp hY).2,away v,map_zero]

lemma outside (u : ¬ X ⊆ Λ) (A : Op (Bits X)) :
    total Λ (single X A) = 0 := by
  apply sum_eq_zero
  intro Y hY
  have p := (mem_supports.mp hY).2
  rw [term_eq p,away (show Y ≠ X from fun e => u (e ▸ p)),map_zero]

variable (U : α → Region d) (A : ∀ i, Op (Bits (U i)))

def make : Interaction d := ∑ i, single (U i) (A i)

lemma decompose (Λ : Region d) :
    total Λ (make U A) = ∑ i, total Λ (single (U i) (A i)) := by
  rw [make,total]
  simp only [total]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun X hX => ?_
  simp only [term_eq (mem_supports.mp hX).2,Finset.sum_apply,map_sum]

lemma retain (t : ∀ i, U i ⊆ Λ) (h : ∀ i, (U i).Nonempty) :
    total Λ (make U A) = ∑ i, localOp (t i) (A i) := by
  rw [decompose]
  exact sum_congr rfl fun i _ => inside (t i) (h i) _

lemma discard (t : ∀ i, ¬ U i ⊆ Λ) : total Λ (make U A) = 0 := by
  rw [decompose]
  exact sum_eq_zero fun i _ => outside (t i) _

lemma hermitian (a : ∀ i, (A i).IsHermitian) (Λ : Region d) : HermitianOn Λ (make U A) := by
  intro X _
  rw [IsHermitian,make,Finset.sum_apply,conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : X = U i
  · subst X
    rw [at_support,(a i).eq]
  rw [away h,conjTranspose_zero]

lemma finite_range {R : ℕ} (a : ∀ i, Small (U i) R) (Λ : Region d) :
    RangeOn Λ (make U A) R := by
  intro X _ v
  by_cases h : ∃ i, X = U i
  · obtain ⟨i,rfl⟩ := h
    exact a i
  have v' := not_exists.mp h
  exfalso
  apply v
  rw [make,Finset.sum_apply]
  exact sum_eq_zero fun i _ => away (v' i) _

lemma incident_sum (Λ : Region d) (x : Site d) :
    ∑ X ∈ supports Λ, (if x ∈ X then ‖make U A X‖ else 0) ≤
      ∑ i, if x ∈ U i then ‖A i‖ else 0 := by
  have p (X : Region d) : (if x ∈ X then ‖make U A X‖ else 0) ≤
      ∑ i, if x ∈ X then ‖single (U i) (A i) X‖ else 0 := by
    rw [sum_ite_irrel,make,Finset.sum_apply]
    split
    · exact norm_sum_le _ _
    · simp
  refine (sum_le_sum fun X _ => p X).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have z (Y : Region d) (_ : Y ∈ supports Λ) (h : Y ≠ U i) :
      (if x ∈ Y then ‖single (U i) (A i) Y‖ else 0) = 0 := by simp [away h]
  by_cases h : U i ∈ supports Λ
  · rw [sum_eq_single_of_mem _ h z,at_support]
  · rw [sum_eq_zero fun X g => z X g (fun a => h (a ▸ g))]
    split <;> simp

lemma incident {J : ℝ} {k : ℕ} (hj : 0 ≤ J) (u : ∀ i, ‖A i‖ ≤ J)
    (v : ∀ x : Site d, (univ.filter fun i => x ∈ U i).card ≤ k) (Λ : Region d) :
    Incident Λ (make U A) (k*J) := by
  intro x _
  refine (incident_sum U A Λ x).trans ?_
  rw [← sum_filter]
  refine (sum_le_sum fun i _ => u i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (v x)) hj

end Assembly
end Gibbs
