import Gibbs.Open3.Mixture
import Gibbs.Open3.Rate

/-!
# Combining the two scales

All the hypotheses involving the additional labels are in Optional.Plan.
No observable expansion is used in the large-object estimate.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

variable {K : ℕ} {x' y' z' : ℂ} {f : Region d → Region d}

theorem mixing (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (s : Scale d 50 480) (l : Fits H M s.q)
    (t : Optional.Plan H.objects f card K (H.gain M))
    (v : ∀ C ∈ H.objects, shadow Λ C ⊆ f C)
    (p : Probe M N X) (y : Probe M I Y)
    (b : Profile.PairAt N I J Λ X Y 50) (u : Dominates M J)
    (j : X.Nonempty) (k : Y.Nonempty) (o : 50 ≤ r) (e : Apart r X Y)
    (a₁ : Signed.Evaluates H.objects (H.gain M) (H.mean M N) x')
    (a₂ : Signed.Evaluates H.objects (H.gain M) (H.mean M I) y')
    (a₃ : Signed.Evaluates H.objects (H.gain M) (H.mean M J) z') :
    ‖z'-x'*y'‖ ≤ prefactor K * X.card * Y.card * Real.exp (-decay K*r) := by
  have d : Apart 50 X Y := fun _ i _ a w => e _ i _ a (w.mono o)
  have q₁ := h.bounded p.dom
  have q₂ := h.bounded y.dom
  refine le_trans ?_ (prefactor_far j k o K)
  exact t.mixes h.normalizes e (Λ := Λ)
    (Signed.depends_trim _ (H.mean M N)) (Signed.depends_trim _ (H.mean M I))
    q₁ (q₁.trim _) (q₂.trim _)
    (fun _ i => trimmed g m h p s l v i (r/4))
    (fun _ i => trimmed g m h y s l v i (r/4))
    (fun _ _ => covariance g m h p y d b u s l e _)
    (errorAt_nonneg _ _) (errorAt_nonneg _ _) (errorAt_nonneg _ _) a₁ a₂ a₃

theorem raw_mixing (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (s : Scale d 50 480) (l : Fits H M s.q)
    (t : Optional.Plan H.objects f card K (H.gain M))
    (v : ∀ C ∈ H.objects, shadow Λ C ⊆ f C)
    (a : Complete H.code 50 120) (a' : Disjoint H.code.cells H.paths) (a'' : H.paths ⊆ Λ)
    (p : Probe M N X) (y : Probe M I Y)
    (b : Profile.PairAt N I J Λ X Y 50) (u : Dominates M J)
    (j : X.Nonempty) (k : Y.Nonempty) (o : 50 ≤ r) (e : Apart r X Y)
    (a₁ : H.raw N = x' * H.raw M) (a₂ : H.raw I = y' * H.raw M)
    (a₃ : H.raw J = z' * H.raw M) :
    ‖z'-x'*y'‖ ≤ prefactor K * X.card * Y.card * Real.exp (-decay K*r) :=
  mixing g m h s l t v p y b u j k o e (h.eval_raw a a' a'' a₁)
    (h.eval_raw a a' a'' a₂) (h.eval_raw a a' a'' a₃)

end Bath
end Gibbs.Open3
