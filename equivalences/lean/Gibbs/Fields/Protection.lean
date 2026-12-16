import Gibbs.Fields.Agreement

/-! # Nonvanishing along the segment and in one additional field -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
structure Protected (wt : α → ℝ) (b : α → ι → Bool) (K δ : ℝ) : Prop where
  base (A : Finset ι) ⦃z⦄ : Continuation.Near K δ z → Z wt b A z ≠ 0
  extra (A : Finset ι) (i : ι) ⦃z u : ℂ⦄ : Continuation.Near K δ z → ‖u‖ < δ →
    Z wt b A z + activity u * marked wt b A i z ≠ 0

def Estimate (K δ B : ℝ) := ∀ z X Y : ℂ, Continuation.Near K δ z → X ≠ 0 →
  (∀ u : ℂ, ‖u‖ < δ → X + activity u * Y ≠ 0) → ‖(X + activity z * Y) / X‖ ≤ B

lemma Protected.step (s : Protected wt b K δ) (u : Estimate K δ B) (p : i ∉ A) :
    Bounded K δ B (Fields.step wt b A i) := by
  intro z h
  refine ⟨(diff ..).div (diff ..) (s.base _ h),?_⟩
  rw [Fields.step,add_site p]
  exact u z _ _ h (s.base _ h) (fun _ k => s.extra A i h k)

lemma origin (h : 0 ≤ K) (p : 0 < δ) : Continuation.Near K δ 0 :=
  ⟨0,le_rfl,h,by simpa using p⟩
lemma target (h : 0 ≤ K) (p : 0 < δ) : Continuation.Near K δ K :=
  ⟨K,h,le_rfl,by simpa using p⟩

end Gibbs.Fields
