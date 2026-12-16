import Gibbs.Padding.Real

/-! # A regular family of padded arrays with arbitrary real terminal masks -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
def full (K : ℝ) (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ) : Sample 2 :=
  ⟨padded k,⟨_,_,rfl⟩,table k (circuit k) K + balanced r (Fields.common A t),
    Physical.hermitian.add (real_balanced r A t)⟩

def exposed (K : ℝ) (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ) : Sample 2 :=
  (full K r A t).cut (square k) ⟨_,_,rfl⟩ (inner k)

def family (K : ℝ) : Family 2 := {S | ∃ k, ∃ r : Bits (ends k), ∃ A, ∃ t : ℝ,
  0 ≤ t ∧ t ≤ K ∧ S = full K r A t}

lemma exposed_mem (l : 0 ≤ t) (u : t ≤ K) :
    exposed K r A t ∈ localize (family K) :=
  ⟨full K r A t,⟨k,r,A,t,l,u,rfl⟩,inner k,rfl⟩

theorem regular (p : 0 ≤ K) : Regular (family K) := by
  refine ⟨max stride 1,limit K+(K+(9:ℕ)*K),?_,?_,?_⟩
  · unfold limit
    positivity
  · rintro _ ⟨k,r,A,t,l,u,rfl⟩
    exact Physical.finite_range.add balanced_range
  rintro _ ⟨k,r,A,t,l,u,rfl⟩
  exact (norm_limit p).add (balanced_incident p (uniform A l u))

end Gibbs.Padding
