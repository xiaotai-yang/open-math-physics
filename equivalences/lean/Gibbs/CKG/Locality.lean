import Gibbs.Hamiltonian.Locality
import Gibbs.Fourier.Signal

/-!
# Locality of a single exact CKG generator

The condition on the exterior is used only when n is at least twice the
interaction range. This convention includes the innermost ball without
requiring a special definition of small-radius approximants.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

lemma pauli_norm (a : Axis) : ‖pauli a‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Unitary.mem_iff, star_eq_conjTranspose, (pauli_hermitian a).eq]
  exact ⟨pauli_square a, pauli_square a⟩

namespace CKG

variable {d R : ℕ} {J C c : ℝ}

def SeedBound (d R : ℕ) (J C c : ℝ) : Prop :=
  ∀ {Λ : Region d} {D : Interaction d} {H : Energy (Bits Λ)}
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Energy κ}
    (x : Λ) (a : Axis) (n : ℕ), HermitianOn Λ D → RangeOn Λ D R → Incident Λ D J →
    H.mat = total Λ D →
    (∀ s : ℕ, s+2*R = n →
      Agrees (hood_sub : hood Λ {x.val} (s+R) ⊆ Λ) (total Λ D) f E.mat) →
    ∀ A, ‖f (single H (onsite Λ (x,a)) A) -
      single E (f (onsite Λ (x,a))) (f A)‖ ≤ C * exp (-c*n) * ‖A‖

lemma retract_cost {n m : ℕ} (hc : 0 < c) (hC : 0 ≤ C) {z B : ℝ} (hb : 0 ≤ B)
    (p : z ≤ C * B) (q : ∀ s : ℕ, s+m = n → z ≤ C * exp (-c*s) * B) :
    z ≤ C * exp (c*m) * exp (-c*n) * B := by
  rw [mul_assoc C, ← exp_add]
  rcases le_total m n with h|h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : c*m + -c*((m+s:ℕ):ℝ) = -c*s := by push_cast; ring
    rw [e]
    exact q s (add_comm s m)
  · apply p.trans
    apply mul_le_mul_of_nonneg_right _ hb
    apply le_mul_of_one_le_right hC
    apply one_le_exp
    have a : (n:ℝ) ≤ m := Nat.cast_le.mpr h
    linarith [mul_le_mul_of_nonneg_left a hc.le]

theorem seed_locality (d R : ℕ) (hJ : 0 ≤ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SeedBound d R J C c := by
  obtain ⟨K,hK,u⟩ := rotation_locality d R hJ
  let v := hamSpeed d R J
  have hv := (hamSpeed_pos d R J).le
  let c := Modes.reduced v
  have hc : 0 < c := Modes.reduced_pos hv
  have hs := Modes.seedCost_pos
  refine ⟨Modes.seedCost * (K+2) * exp (c*(2*R:ℕ)),c,by positivity,hc,?_⟩
  intro Λ D H κ _ _ _ f E x a n hd hr hj he h A
  have hp := (onsite_norm Λ (x,a)).le
  apply retract_cost hc (by positivity) (norm_nonneg A)
  · have q := single_norm E ((embed_norm f _).trans hp)
    have y := (embed_norm f _).trans ((single H (onsite Λ (x,a))).le_opNorm A)
    apply (norm_sub_le _ _).trans
    apply (add_le_add (y.trans (mul_le_mul_of_nonneg_right
      (single_norm H hp) (norm_nonneg A))) (((single E _).le_opNorm (f A)).trans
      (mul_le_mul q (embed_norm f A) (norm_nonneg _) hs.le))).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hs hK]) (norm_nonneg A)
  · intro s e
    apply single_comparison H E f hp hK.le hv _ A
    intro t
    let P := renameOp (readBit x.val) (pauli a)
    have p : ‖P‖ ≤ 1 := (embed_norm _ _).trans (pauli_norm a).le
    have k := u x s hd hr hj he (h s e) P t
    apply k.trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) p) (exp_nonneg _)

end CKG
end Gibbs
