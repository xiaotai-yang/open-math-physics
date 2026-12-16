import Gibbs.Interchange.TwoSteps

/-! # Errors add when changing both conjugations -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Register Purity Alignment Double Remote Refinement
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d}
  {U U₀ : Op (G.V Λ)} {v : Vacuum G} {W₀ : Op (D.V Λ × G.V Λ)}
  {L M : Op (D.V Λ × G.V Λ)}


def middle (W : Op (μ × κ)) (X : Op (μ × μ × κ)) :=
  act (transposer μ κ) (act (mounted W) X)

lemma mid_norm (w : W ∈ unitary _) (X : Op (μ × μ × κ)) :
    ‖middle W X‖ = ‖X‖ := by
  rw [middle,act_norm trans_unit,act_norm (Recovery.map_unitary _ w)]

lemma first_error (W V : Op (μ × κ)) (X : Op (μ × μ × κ)) :
    dist (middle W X) (middle V X) =
    dist (act (mounted W) X) (act (mounted V) X) := by
  rw [middle,middle,dist_eq_norm,←act_sub,act_norm trans_unit,dist_eq_norm]

lemma accuracy (w : W ∈ unitary _)
    (f : dist (act (mounted W) X) (act (mounted V) X) ≤ a)
    (g : dist (back (mounted W) (middle V X)) (back (mounted V) (middle V X)) ≤ b) :
    dist (act (change W) X) (act (change V) X) ≤ a+b := by
  rw [formula,formula]
  refine (dist_triangle _ (back (mounted W) (middle V X)) _).trans (add_le_add ?_ g)
  rw [← first_error W V,dist_eq_norm] at f
  rw [dist_eq_norm,back,back,←Matrix.sub_mul,←Matrix.mul_sub]
  let A := middle W X - middle V X
  have k : mounted W ∈ unitary _ := Recovery.map_unitary _ w
  have u : ‖(mounted W)ᴴ * A * mounted W‖ = ‖A‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ k,
      CStarRing.norm_mem_unitary_mul _ (show (mounted W)ᴴ ∈ unitary _ from Unitary.star_mem k)]
  exact u.le.trans f

end Gibbs.Interchange
