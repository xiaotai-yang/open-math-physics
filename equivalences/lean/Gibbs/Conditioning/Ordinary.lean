import Gibbs.Conditioning.Pairing
import Gibbs.Conditioning.Effect

/-!
# Conditioning an ordinary correlation by a single updated Hamiltonian
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs
open CKG
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {D : Energy κ} {E : Op κ} {f : Op ι →⋆ₐ[ℂ] Op κ} {K v s : ℝ}

def pairingError (K v s : ℝ) := (1/8)*sechCost*sechCost*(K+2)*exp (-(Modes.reduced v)*s)

lemma pairingError_nonneg (h : 0 ≤ K) (v s : ℝ) : 0 ≤ pairingError K v s := by
  have := sechCost_nonneg
  unfold pairingError
  positivity

lemma conditionError_nonneg (h : 0 ≤ K) (v s : ℝ) : 0 ≤ conditionError K v s := by
  have := logCost_nonneg
  unfold conditionError
  positivity

lemma Distant.slow (p : Distant D E f K v s) (e : ‖E‖ ≤ 1)
    (hk : 0 ≤ K) (hv : 0 ≤ v) (hs : 0 ≤ s) (G : Op ι) :
    SlowComm D E (f G) ((K * ‖G‖ + 2*‖G‖) * exp (-(Modes.reduced v)*s)) := by
  apply SlowComm.of_exponential hv hs (by positivity) (by positivity) (p G)
  intro t
  refine (commutator_cost _ _).trans ?_
  exact mul_le_mul (by simpa using (mul_le_mul_of_nonneg_left e zero_le_two))
    ((D.rotate_norm t _).trans (embed_norm f G)) (norm_nonneg _) zero_le_two

variable [Nonempty ι] [Nonempty κ]

/-- One choice of T handles all tests A whose commutator with D is in the
interior algebra. No lower bound on the effect probability is required. -/
theorem Distant.ordinary (p : Distant D E f K v s) (hp : E.PosSemidef) (e : ‖E‖ ≤ 1)
    (hk : 0 ≤ K) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    ∃ T : Energy κ, (∀ F, Commute (T.mat-D.mat) (f F)) ∧
      ∀ (A : Op κ) (G : Op ι), Commute E A → brack D.mat A = f G →
        ‖D.gibbs.mean (A*E) - D.gibbs.mean E * T.gibbs.mean A‖ ≤
          pairingError K v s * ‖G‖ + conditionError K v s * ‖A‖ := by
  obtain ⟨T,w,a⟩ := p.condition hp e hk hv hs
  refine ⟨T,w,fun A G c g => ?_⟩
  have u := p.slow e hk hv hs G
  rw [← g] at u
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.symmetric E A) _).trans
    (add_le_add ?_ (a A))
  exact (D.pairing_estimate u (by positivity) c).trans (le_of_eq (by unfold pairingError;ring))

end Gibbs
