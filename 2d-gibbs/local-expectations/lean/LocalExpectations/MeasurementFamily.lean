import LocalExpectations.LocalMeasurement
import LocalExpectations.PassFamily

/-!
# The measurement for all Hamiltonians on one torus

A `PassFamily` contains the two passes of every Hamiltonian on one torus. The regions do not depend on the
Hamiltonian, and the matrices at a place depend only on the terms near this place. This file makes the designs
of the measurement for all these Hamiltonians with one geometry and with one set of random choices.

* `PassFamily.design`: the design for the Hamiltonian `H`.
* `PassFamily.SameTerms`: two Hamiltonians have the same terms near a place of the mesh.
* `PassFamily.flagStep_congr`: the step `p` of the measurement depends only on the terms near `p`.
* `PassFamily.pattern_congr₁`, `PassFamily.pattern_congr₂`: the fields of the pattern at a junction or at a
  corridor depend only on the digits and on the terms near this place.

The labels of the pattern depend only on the digits, see `Design.patLab_local`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

namespace PassFamily

open StepChoices (DigitsAgree)

variable {q R : ℕ} [NeZero q] {b : ℝ} {L n : ℕ} [NeZero L] [NeZero n] {sq : Site L → Vtx n}
  {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} {B : ℝ} {N₁ N₂ : ℕ}
  (F : PassFamily q R b sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂)

/-- The geometry does not depend on the Hamiltonian. -/
theorem geometryOf_eq (H H' : Interaction L q R b) : geometryOf (F.P H) = geometryOf (F.P H') := by
  obtain ⟨-, h₁, -, -, h₂, h₃⟩ := F.geom₁ H H'
  obtain ⟨h₄, h₅, -⟩ := F.geom₂ H H' ∅ (fun v => Classical.choice ((F.P H).nonempty_Ξ v))
    fun v => Classical.choice ((F.P H').nonempty_Ξ v)
  unfold geometryOf
  rw [h₁, h₂, h₃, h₄, h₅]

theorem isGeometry (H₀ H : Interaction L q R b) : IsGeometry (geometryOf (F.P H₀)) (F.P H) :=
  F.geometryOf_eq H H₀ ▸ isGeometry_geometryOf (F.P H)

/-- **The two Hamiltonians have the same terms near the place `v₀` of the mesh**: in the neighborhoods of all
junctions and corridors within mesh distance `r`. -/
def SameTerms (H H' : Interaction L q R b) (v₀ : Vtx n) (r : ℕ) : Prop :=
  (∀ v, supDist v v₀ ≤ r → ∀ Z ⊆ F.near₁ v, H.term Z = H'.term Z) ∧
    ∀ e : Edg n, supDist e.1 v₀ ≤ r → ∀ Z ⊆ F.near₂ e, H.term Z = H'.term Z

/-- Hamiltonians with the same terms near a place have the same data there. -/
theorem agreeNear (Γ : MeshRegions L n) {H H' : Interaction L q R b} {v₀ : Vtx n} {r : ℕ}
    (h : F.SameTerms H H' v₀ r) :
    (dataOf (F.P H) Γ fun v => F.ι H v).AgreeNear (dataOf (F.P H') Γ fun v => F.ι H' v) v₀ r := by
  refine dataOf_agreeNear Γ (F.ι H) (F.ι H') (fun v hv => ?_) fun e he ξ => ?_
  · obtain ⟨-, h₁, -, h₂, -, -, h₃⟩ := F.local₁ H H' v (h.1 v hv)
    exact ⟨h₂, h₁, h₃⟩
  · obtain ⟨-, -, -, h₁, -, -, h₂, h₃⟩ := F.local₂ H H' ∅ ∅ ξ ξ e (testedAll e).2 (testedAll e).2 (h.2 e he)
      rfl rfl
    exact ⟨h₁, h₂, h₃⟩

variable {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc : ℕ}
  (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂) (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4) (hB : 1 ≤ B)

/-- **The design of the measurement for the Hamiltonian `H`.** Its geometry is that of `H₀`, which is the same
for all Hamiltonians. The random choices `ch` do not depend on `H`. -/
def design (H₀ H : Interaction L q R b) :
    Design q (geometryOf (F.P H₀)) p₁ p₂ D₁ D₂ k Nc N₁ N₂ ((N₁ : ℝ)⁻¹ * B⁻¹ ^ 3) :=
  Design.ofPasses (F.isGeometry H₀ H) (fun v => (F.ι H v).surjective) ch hδ₁ hδ₂ hB

/-- The link to the patterns of the passes. -/
theorem realizes_design (H₀ H : Interaction L q R b) :
    (F.design ch hδ₁ hδ₂ hB H₀ H).Realizes (F.P H) fun v => F.ι H v :=
  Design.realizes_ofPasses _ _ ch hδ₁ hδ₂ hB

theorem design_toStepChoices (H₀ H : Interaction L q R b) :
    (F.design ch hδ₁ hδ₂ hB H₀ H).toStepChoices = ch := rfl

theorem design_toPassData (H₀ H : Interaction L q R b) : (F.design ch hδ₁ hδ₂ hB H₀ H).toPassData =
    dataOf (F.P H) (geometryOf (F.P H₀)) fun v => F.ι H v := rfl

variable {H₀ H H' : Interaction L q R b}

/-- **The step `p` depends only on the terms of the Hamiltonian near `p`.** -/
theorem flagStep_congr {κ : ℝ} (hκ : (F.design ch hδ₁ hδ₂ hB H₀ H).Lower κ)
    (hκ' : (F.design ch hδ₁ hδ₂ hB H₀ H').Lower κ) (p : Step n)
    (h : F.SameTerms H H' p.loc (stepReach D₁ D₂)) :
    (F.design ch hδ₁ hδ₂ hB H₀ H).flagStep hκ p = (F.design ch hδ₁ hδ₂ hB H₀ H').flagStep hκ' p :=
  Design.ofPasses_flagStep_congr ch _ _ _ _ hδ₁ hδ₂ hB hκ hκ' p (F.agreeNear _ h)

variable {y y' : Step n → Fin k → Fin q} {Q Q' : Finset (Step n)}

/-- **The fields of the pattern at a junction** depend only on the digits and on the terms near it. -/
theorem pattern_congr₁ {v : Vtx n} (h : F.SameTerms H H' v 0) (hy : DigitsAgree D₁ D₂ y y' Q Q' v) :
    (v ∈ ch.left₁ y Q ↔ v ∈ ch.left₁ y' Q') ∧ ch.ξ y v = ch.ξ y' v ∧
      (F.design ch hδ₁ hδ₂ hB H₀ H).patO y Q v = (F.design ch hδ₁ hδ₂ hB H₀ H').patO y' Q' v ∧
        (F.design ch hδ₁ hδ₂ hB H₀ H).H₁ y v = (F.design ch hδ₁ hδ₂ hB H₀ H').H₁ y' v :=
  Design.pattern_congr₁ ((F.design_toStepChoices ch hδ₁ hδ₂ hB H₀ H).trans
    (F.design_toStepChoices ch hδ₁ hδ₂ hB H₀ H').symm) (F.agreeNear _ h) hy

/-- **The fields of the pattern at a corridor** depend only on the digits and on the terms near it. -/
theorem pattern_congr₂ {e : Edg n} (h : F.SameTerms H H' e.1 0) (hy : DigitsAgree D₁ D₂ y y' Q Q' e.1) :
    (e ∈ ch.tested₂ y Q ↔ e ∈ ch.tested₂ y' Q') ∧ (e ∈ ch.good₂ y Q ↔ e ∈ ch.good₂ y' Q') ∧
      (F.design ch hδ₁ hδ₂ hB H₀ H).patO₂ y Q e = (F.design ch hδ₁ hδ₂ hB H₀ H').patO₂ y' Q' e ∧
      (F.design ch hδ₁ hδ₂ hB H₀ H).H₂ y e = (F.design ch hδ₁ hδ₂ hB H₀ H').H₂ y' e ∧
      (F.design ch hδ₁ hδ₂ hB H₀ H).patE₁ y e = (F.design ch hδ₁ hδ₂ hB H₀ H').patE₁ y' e ∧
      (F.design ch hδ₁ hδ₂ hB H₀ H).patE₂ y e = (F.design ch hδ₁ hδ₂ hB H₀ H').patE₂ y' e :=
  Design.pattern_congr₂ ((F.design_toStepChoices ch hδ₁ hδ₂ hB H₀ H).trans
    (F.design_toStepChoices ch hδ₁ hδ₂ hB H₀ H').symm) (F.agreeNear _ h) hy

end PassFamily

end LocalExpectations
