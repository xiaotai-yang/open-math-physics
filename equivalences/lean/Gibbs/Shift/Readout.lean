import Gibbs.Shift.Apply

/-! # A common Hilbert–Schmidt estimate for either orientation -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E}

def observe (L : Energy μ) (i : μ) : Matrix μ κ ℂ →L[ℝ] Matrix Unit κ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Z => probe L i * Z
    map_add' := fun _ _ => Matrix.mul_add _ _ _
    map_smul' := fun a X => Matrix.mul_smul _ a X }

theorem readout (p : L.mat.PosDef) (q : T.PosSemidef) (k : 0 ≤ G)
    (u : G ≤ L.mat) (v : 0 ≤ b) (c : ContinuousOn f (Set.uIcc (0:ℝ) 1))
    (r : E →L[ℝ] Matrix μ κ ℂ)
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ W : Matrix μ κ ℂ,
      r (f t) = solve L.mat T t (G*W) ∧ gap t * ‖W‖ ≤ b) :
    matHsNorm (r (∫ t in (0:ℝ)..1, f t)) ≤ 2*b*√(Envelope.mass G) := by
  apply combine p k u v
  intro i
  let F := (observe L i).comp r
  change ‖F (∫ t in (0:ℝ)..1, f t)‖ ≤ _
  rw [←F.intervalIntegral_comp_comm c.intervalIntegrable]
  apply integrated (Levels.real_pos p i)
  · rw [←Set.uIcc_of_le zero_le_one]
    exact F.continuous.comp_continuousOn c
  intro t h
  obtain ⟨W,w,g⟩ := e t h
  change gap t * (mix (L.E i) t * ‖probe L i * r (f t)‖) ≤ _
  rw [w]
  exact row p q h g G i

end Gibbs.Shift
