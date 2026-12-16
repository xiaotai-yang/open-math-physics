import Gibbs.Recovery.Columns

/-!
# Dual formulation of the column bound

Test all columns on a given subsystem after any common left contraction.
Moving through a unitary evolution only conjugates this contraction. A
finite initial bound suffices, regardless of how many labels it costs.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery
variable {e : Op ι →⋆ₐ[ℂ] Op μ} {X : Col μ α} {U : Op μ}

def Tests (α : Type*) [Fintype α] (e : Op ι →⋆ₐ[ℂ] Op μ) : Set (Probe (Col μ α)) :=
  {φ | ∀ X ∈ Inside α e, ∀ U, ‖U‖ ≤ 1 → ‖φ (left α U X)‖ ≤ 1}

variable {φ : Probe (Col μ α)}

lemma test_left (h : φ ∈ Tests α e) (k : ‖U‖ ≤ 1) :
    φ.comp (left α U) ∈ Tests α e := by
  intro X p V v
  have a : left α U (left α V X) = left α (U*V) X := by
    funext i
    rw [left_apply,left_apply,left_apply, Matrix.mul_assoc]
  rw [ContinuousLinearMap.comp_apply,a]
  exact h _ p _ ((norm_mul_le _ _).trans (mul_le_one₀ k (norm_nonneg _) v))

lemma test_read [Nonempty μ] (h : φ ∈ Tests α e) (p : X ∈ Inside α e) :
    ‖φ X‖ ≤ 1 := by
  have a : left α (1:Op μ) X = X := funext fun i => by rw [left_apply,one_mul]
  simpa only [a] using h _ p 1 (norm_one.le)

lemma test_finite [Nonempty ι] (h : φ ∈ Tests α e) (p : ‖X‖ ≤ 1) :
    ‖φ X‖ ≤ Fintype.card α := by
  classical
  let Z (j : α) := fun i : α => if i = j then (1 : Op ι) else 0
  let Y (j : α) := fun i : α => e (Z j i)
  have z (j : α) : Y j ∈ Inside α e := by
    refine ⟨Z j,?_,fun i => rfl⟩
    rw [SmallCol, sum_eq_single j]
    · simp [Z]
    · intro i _ hij
      simp [Z,hij]
    · simp
  have a : X = ∑ j, left α (X j) (Y j) := by
    funext i
    rw [Finset.sum_apply, sum_eq_single i]
    · simp [left_apply,Y,Z]
    · intro j _ hj
      simp [left_apply,Y,Z,Ne.symm hj]
    · simp
  have f (j : α) := h _ (z j) _ ((norm_le_pi_norm X j).trans p)
  conv_lhs => rw [a,map_sum]
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun i _ => f i)).trans (by simp)

def UnitaryMoves (D : Moves (Col μ α)) : Prop :=
  (∀ L ∈ D.step, ∀ t : ℝ, ∃ U ∈ unitary (Op μ), evolution L t = turn α U) ∧
  (∀ P ∈ D.pulse, ∃ U ∈ unitary (Op μ), P = turn α U)

variable {D : Moves (Col μ α)}

lemma UnitaryMoves.control [Nonempty ι] (m : UnitaryMoves D) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    Controlled D (Inside α f) (Tests α e) := by
  refine ⟨fun _ h => (inside_small h).norm,?_,?_,
    ⟨Fintype.card α,by positivity,fun _ h _ k => test_finite h k⟩⟩
  · intro L l t _ x
    obtain ⟨U,u,a⟩ := m.1 L l t
    rw [a]
    exact turn_norm u _
  · intro P p x
    obtain ⟨U,u,a⟩ := m.2 P p
    rw [a]
    exact turn_norm u _

lemma slide_left (α : Type*) [Fintype α] {W : Op μ} (w : W ∈ unitary (Op μ)) (U : Op μ) :
    (turn α W).comp (left α U) = (left α (W*U*Wᴴ)).comp (turn α W) := by
  apply ContinuousLinearMap.ext
  intro X
  funext i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, turn_apply, left_apply,
    left_apply,turn_apply]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, show Wᴴ * W = 1 from w.1, one_mul]

lemma UnitaryMoves.test (m : UnitaryMoves D) {t : ℝ} (b : Back D (Tests α e) t φ)
    (h : ‖U‖ ≤ 1) : Back D (Tests α e) t (φ.comp (left α U)) := by
  induction b generalizing U with
  | read a => exact .read (test_left a h)
  | @step t ψ L s _ l hs ih =>
    obtain ⟨W,w,a⟩ := m.1 L l s
    rw [ContinuousLinearMap.comp_assoc, a, slide_left α w, ← a,
      ← ContinuousLinearMap.comp_assoc]
    exact (ih (by rw [CStarRing.norm_mul_mem_unitary _
      (show Wᴴ ∈ unitary _ from Unitary.star_mem w), CStarRing.norm_mem_unitary_mul _ w]
                  exact h)).step l hs
  | @pulse t ψ P _ p ih =>
    obtain ⟨W,w,a⟩ := m.2 P p
    rw [ContinuousLinearMap.comp_assoc, a, slide_left α w, ← a,
      ← ContinuousLinearMap.comp_assoc]
    exact (ih (by rw [CStarRing.norm_mul_mem_unitary _
      (show Wᴴ ∈ unitary _ from Unitary.star_mem w), CStarRing.norm_mem_unitary_mul _ w]
                  exact h)).pulse p

end Recovery
end Gibbs
