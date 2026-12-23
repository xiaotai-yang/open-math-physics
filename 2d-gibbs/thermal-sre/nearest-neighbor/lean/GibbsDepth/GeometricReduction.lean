import GibbsDepth.ChangeOfScale
import GibbsDepth.LengthSteps

/-!
# Corollary 1 from the initial ensemble

One change of scale, Proposition 14 in its geometric form, is proved in `ChangeOfScale.lean`. So the only
remaining hypothesis for Proposition 1 and Corollary 1 is Theorem 2, the initial ensemble `InitialEnsemble`.
-/

namespace GibbsDepth

/-- **Corollary 1 from Theorem 2.** If the initial ensemble exists with the mesh bound `m ≤ exp (C (1 + b)^e)`,
then Gibbs states have block ensembles with the diameter of Corollary 1 and the exponent `e`. -/
theorem blockDiameter_of_initial {q r₀ e : ℕ} [NeZero q] (h : 2 ≤ q → InitialEnsemble q r₀ e) :
    BlockDiameterTheorem q r₀ e :=
  blockDiameter_of_steps_all (fun hq _ _ hC hc => weakFormChange q hq hC hc) h

end GibbsDepth
