import Gibbs.Production.Blocks
import Gibbs.Production.Physical
import Gibbs.Recovery.Gram

/-! # Total energy of an amplitude with idle memory -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

variable {d : ℕ} {T : State κ}

def withMemory (H : Sample d) (A : Op (H.Space × κ)) :=
  ∑ i, ∑ j, Rows.patch H.energy H.sites (blockMap i j A)

lemma idle_trace (H : Sample d) (p : T.Faithful) (A : Op (H.Space × κ)) :
    -(trace ((wrap (H.target.prod T) A)ᴴ *
      wrap (H.target.prod T) (amplify H.sampler κ A))).re =
        withMemory H (wrap (H.target.prod T) A) := by
  rw [Recovery.trace_blocks,withMemory]
  simp only [Complex.re_sum,←Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  obtain ⟨C,u,v⟩ := wrap_blocks H.faithful p H.sampler i j A
  change -(trace ((blockMap i j (wrap (H.target.prod T) A))ᴴ *
    blockMap i j (wrap (H.target.prod T) (amplify H.sampler κ A)))).re = _
  rw [u,v]
  exact patch_trace H.energy C

lemma idle_mid (H : Sample d) (p : T.Faithful) {S : State (H.Space × κ)}
    (q : S.Faithful) :
    mid (amplify H.sampler κ) (H.target.prod T) S = withMemory H (S.eval sqrt) := by
  have h := idle_trace H p (X (H.target.prod T) S (1/2))
  rw [mid_trace (H.target.prod_faithful T H.faithful p) q]
  rw [wrap_mid _ q] at h
  exact h

theorem complete (H : Sample d) (p : T.Faithful) {S : State (H.Space × κ)}
    (q : S.Faithful) :
    π * withMemory H (S.eval sqrt) ≤ rate (amplify H.sampler κ) (H.target.prod T) S := by
  rw [←idle_mid H p q]
  exact idle H.energy (onsite_hermitian H.sites) p q

end Gibbs.Production
