import Gibbs.Changed.Site

/-! # An exterior of arbitrary norm creates exponentially little energy inside -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Changed
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Parent
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op μ →⋆ₐ[ℂ] Op κ}
  {ρ σ : State μ} {A B P : Op μ} {Q : Op κ} {D : Energy μ} {H : Energy κ}
  {a b c C L u v r T : ℝ}
  {d R s n m : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}

def SmallEnergy (F : Family d) (R : ℕ) (C c : ℝ) : Prop :=
  ∀ Z ∈ F, ∀ {W S : Region d}, W ⊆ Z.sites → ∀ E : Exterior Z.sites W,
    ∀ n : ℕ, hood Z.sites S (n+R) ⊆ W →
      amp (altered Z E) (region Z.energy S) ≤ S.card * (C * exp (-c*n))

theorem small_energy (h : Regular F) :
    ∃ R : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SmallEnergy F R C c := by
  obtain ⟨R,J,b⟩ := h
  obtain ⟨C,y,k⟩ := movement d R b.nonneg
  have m := bound_nonneg d R J
  refine ⟨R,Parent.bound d R J*C+1,radiusRate d R J,by positivity,radiusRate_pos _ _ _,?_⟩
  intro Z l W S u E n e
  have g (x) (hx : x ∈ terms Z.sites S) := site_bound k y b l x u E
    ((seed_cover x (mem_filter.mp hx).2 (n+R)).trans e)
  rw [region_eq]
  apply (sum_estimate _ _ _ g).trans
  exact mul_le_mul (Nat.cast_le.mpr (terms_card _ _))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_nonneg _))
    (by positivity) (Nat.cast_nonneg _)

lemma fixed (Z : Sample d) (S : Region d) :
    amp (reference Z) (region Z.energy S) = 0 := by
  have h := kills (region_psd Z.energy S) (pure_purification Z.target)
    (show wt (reference Z) (region Z.energy S) = 0 from
      (region_mean Z.energy S (vector_doubled Z.target (idOp _))).trans (patch_vanish Z S))
  apply le_antisymm _ (nn _ _)
  apply (on_pure (pure_purification Z.target) _).trans
  rw [h,norm_zero]

end Gibbs.Changed
