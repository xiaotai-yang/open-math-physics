import Gibbs.Shift.Dual

/-! # Separate the two positive corrections inside the logarithmic difference -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

def charge (D : Op μ) (F : Op κ) (S : Op μ) (T : Op κ) (M : Op (μ × κ))
    (Z : Matrix μ κ ℂ) :=
  act (K (LogBound.sum D F) (LogBound.sum S T) M) Z

lemma one_side (p : D.PosDef) (q : F.PosDef) (u : (LogBound.sum S T).PosDef)
    (k : 0 ≤ G) (l : G ≤ D) (v : 0 ≤ b)
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, gap t * ‖solve S T t Z‖ ≤ b) :
    matHsNorm (charge D F S T (leftOp μ κ G) Z) ≤ 2*b*√(Envelope.mass G) := by
  refine readout' p q.posSemidef k l v (cont (sum_pd p q.posSemidef) u (leftOp μ κ G))
    (unpack Z) ?_
  intro t h
  refine ⟨solve S T t Z,?_,e t h⟩
  change act (integrand _ _ _ _) Z = _
  rw [integrand,act_mul,act_mul,act_left]
  rfl

lemma other_side (p : D.PosDef) (q : F.PosDef) (u : (LogBound.sum S T).PosDef)
    (k : 0 ≤ H) (l : H ≤ F) (v : 0 ≤ b)
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, gap t * ‖solve S T t Z‖ ≤ b) :
    matHsNorm (charge D F S T (rightOp μ κ Hᵀ) Z) ≤ 2*b*√(Envelope.mass H) := by
  rw [←matHsNorm_conjTranspose]
  refine readout' q p.posSemidef k l v (cont (sum_pd p q.posSemidef) u (rightOp μ κ Hᵀ))
    (flip.comp (unpack Z)) ?_
  intro t h
  refine ⟨(solve S T t Z)ᴴ,?_,by rw [l2_opNorm_conjTranspose];exact e t h⟩
  change (act (integrand _ _ _ _) Z)ᴴ = _
  rw [integrand,act_mul,act_mul,act_right]
  exact backwards p q (Matrix.nonneg_iff_posSemidef.mp k).isHermitian
    (Set.Ioo_subset_Icc_self h) _

end Gibbs.Shift
