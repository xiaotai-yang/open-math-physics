import Gibbs.Replica.Independence

/-! # Consequences of agreement with the original Hamiltonian on both copies -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op H.Space →⋆ₐ[ℂ] Op μ} [Nonempty μ] {D E : Energy μ}
  {v : Together g b} {i : I ⊆ H.sites}

def Clean (H : Sample d) {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (_v : Together g b)
    (i : I ⊆ H.sites) (D : Energy μ) :=
  Agrees i (total H.sites H.D) g D.mat ∧ Agrees i (total H.sites H.D) b D.mat

lemma clean_test (a : Detached H i s ε) (p : 0 ≤ ε) (u : InsensitiveAt H I i s δ)
    (r : CompactChange.Register g) (l : CompactChange.Register b)
    (h : Clean H v (hood_sub : hood H.sites I (6*s) ⊆ H.sites) D) :
    Within (D.gibbs.onAlgebra (see v i))
      ((reduce i H.target).prod (reduce i H.target)) (ε + (0 + δ)) := by
  have t := marginal u l (h.2.restrict (hood_mono (by omega : s ≤ 6*s)))
  exact (independent a p r v h.1).trans ((Within.refl _).both t)

lemma clean_distance (a : Detached H i s ε) (p : 0 ≤ ε) (u : InsensitiveAt H I i s δ)
    (r : CompactChange.Register g) (l : CompactChange.Register b)
    (h : Clean H v (hood_sub : hood H.sites I (6*s) ⊆ H.sites) D)
    (k : Clean H v (hood_sub : hood H.sites I (6*s) ⊆ H.sites) E) :
    Within (D.gibbs.onAlgebra (see v i)) (E.gibbs.onAlgebra (see v i)) (2*(ε + δ)) :=
  ((clean_test a p u r l h).trans (clean_test a p u r l k).symm).relax (by linarith)

end Gibbs.Replica
