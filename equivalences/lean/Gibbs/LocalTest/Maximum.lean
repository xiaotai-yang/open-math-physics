import Gibbs.LocalTest.Improvement

/-! # A support-weighted maximum is already detected on the empty set -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}

def Cleans (w : Vacuum D) (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (F : Op μ →L[ℂ] ℂ) (δ : ℝ) : Prop :=
  ∀ K, Estimate f F δ K → ∀ z ∈ Λ, ∃ S Q, Removal w f F δ K z S Q

lemma Cleans.improve [Nonempty μ] (c : Cleans w f F δ)
    (h : ∀ A, Fixed f A → F A = 0) (e : Estimate f F δ K) (p : 0 < δ) :
    Estimate f F δ (max 0 (shrink δ * K)) := by
  have k : 0 ≤ shrink δ * K := mul_nonneg (by unfold shrink; positivity) e.1
  rw [max_eq_right k]
  refine ⟨k,?_⟩
  intro I u A a
  rcases eq_empty_or_nonempty I with b|⟨z,b⟩
  · subst I
    rw [h A (idle a),norm_zero]
    exact mul_nonneg (mul_nonneg k (cost_pos _ _).le) (norm_nonneg _)
  obtain ⟨S,Q,v⟩ := c K e z (u b)
  exact v.improve e p.le a b

theorem detection [Nonempty μ] (c : Cleans w f F δ) (p : 0 < δ) (y : δ ≤ 1)
    (h : ∀ A, Fixed f A → F A = 0) (a : Placed D f i A) : F A = 0 := by
  by_cases t : A = 0
  · rw [t,map_zero]
  have v := mul_pos (cost_pos δ I) (norm_pos_iff.mpr t)
  have b : ‖F A‖ / (cost δ I * ‖A‖) ≤ 0 := by
    apply Insertion.improve_bound (P := Estimate f F δ) le_rfl
      (show 0 < shrink δ by unfold shrink; positivity) (room p y)
      ⟨_,first f F p.le⟩ (fun _ g => g.1) (fun _ g => c.improve h g p)
    intro L g
    rw [div_le_iff₀ v,←mul_assoc]
    exact g.2 _ _ _ a
  rw [div_le_iff₀ v,zero_mul] at b
  exact norm_le_zero_iff.mp b

end Gibbs.LocalTest
