import Gibbs.Padding.Family

/-! # The complete array has exactly the original uniformly zero-free energy -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
def bare (k : ℕ) (K : ℝ) : Sample 2 :=
  ⟨padded k,⟨_,_,rfl⟩,table k (circuit k) K,Physical.hermitian⟩

lemma bare_mem (k : ℕ) (K : ℝ) : bare k K ∈ collection K :=
  ⟨k,plain,wire,Subset.refl _,rfl⟩

lemma unchanged (K : ℝ) (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ) :
    (full K r A t).energy.mat = (bare k K).energy.mat := by
  rw [Sample.energy_mat,Sample.energy_mat]
  change total (padded k) (_ + balanced r (Fields.common A t)) = _
  rw [total_add,balanced_total,add_zero]
  rfl

theorem global (h : Cold K) : ZeroFree (family K) := by
  intro R
  obtain ⟨δ,p,z⟩ := nonvanishing h R
  refine ⟨δ,p,?_⟩
  rintro S ⟨k,r,A,t,_,_,rfl⟩ V a b
  rw [unchanged]
  exact z _ (bare_mem k K) V a b

end Gibbs.Padding
