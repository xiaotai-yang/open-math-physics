import ThermalSeparability.Separable.Distance

/-!
# The minimum in the statement

Take the same unhalved trace norm as in the paper. Compactness of
the finite convex hull and closedness of the two marginal conditions
give attainment. Thus the witness form and the scalar form of the
conclusion are equivalent, including at error zero.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder NNReal

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem trace_norm_continuous [Nonempty A] : Continuous (trNorm (m:=A) (n:=A)) := by
  apply LipschitzWith.continuous (K:=(Fintype.card A:ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_natCast]
  have k : trNorm (X-Y) ≤ Fintype.card A * ‖X-Y‖ := by
    apply trNorm_le_of_forall_unitary
    intro U hu
    exact (trace_op _).trans_eq (by
      rw [show ‖U*(X-Y)‖ = ‖X-Y‖ from opNorm_mul_unitary_left hu _])
  have l := tr_triangle X Y 0
  have r := tr_triangle Y X 0
  rw [sub_zero,sub_zero] at l r
  rw [tr_reverse Y X] at r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def fixedComparisons (ρ : State (A × B)) : Set (Op (A × B)) :=
  {X | Separable X ∧ matPtrace2 X = (left ρ).mat ∧ matPtrace1 X = (right ρ).mat}

def sepDistance (ρ : State (A × B)) : ℝ :=
  sInf ((fun X => trNorm (ρ.mat-X)) '' fixedComparisons ρ)

theorem fixed_compact (ρ : State (A × B)) : IsCompact (fixedComparisons ρ) := by
  let L : Op (A × B) →ₗ[ℂ] Op A :=
    ⟨⟨matPtrace2,matPtrace2_add⟩,matPtrace2_smul⟩
  have e : Continuous (fun X : Op (A × B) => matPtrace2 X) := L.continuous_of_finiteDimensional
  have f : Continuous (fun X : Op (A × B) => matPtrace1 X) :=
    (ptr A B).continuous_of_finiteDimensional
  exact (compact_sep A B).inter_right ((isClosed_eq e continuous_const).inter
    (isClosed_eq f continuous_const))

theorem distance_minimum (ρ : State (A × B)) :
    IsLeast ((fun X => trNorm (ρ.mat-X)) '' fixedComparisons ρ) (sepDistance ρ) := by
  letI := nonempty_state ρ
  obtain ⟨σ,hσ,ha,hb,_⟩ := approx_two ρ
  have ne : (fixedComparisons ρ).Nonempty :=
    ⟨σ.mat,hσ,(left_mat σ).symm.trans ha,(right_mat σ).symm.trans hb⟩
  have c : Continuous (fun X => trNorm (ρ.mat-X)) :=
    trace_norm_continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨X,hX,g⟩ := (fixed_compact ρ).exists_isMinOn ne c.continuousOn
  have h : IsLeast ((fun Y => trNorm (ρ.mat-Y)) '' fixedComparisons ρ) (trNorm (ρ.mat-X)) :=
    ⟨⟨X,hX,rfl⟩,by rintro _ ⟨Y,hY,rfl⟩;exact g hY⟩
  rwa [sepDistance,h.csInf_eq]

theorem distance_iff {ρ : State (A × B)} {ε : ℝ} :
    sepDistance ρ ≤ ε ↔ Approx ρ ε := by
  constructor
  · intro h
    obtain ⟨X,⟨s,l,r⟩,e⟩ := (distance_minimum ρ).1
    obtain ⟨γ,rfl⟩ := s.state
    exact ⟨γ,s,(left_mat γ).trans l,(right_mat γ).trans r,e.trans_le h⟩
  rintro ⟨γ,s,l,r,e⟩
  exact ((distance_minimum ρ).2
    ⟨γ.mat,⟨s,(left_mat γ).symm.trans l,(right_mat γ).symm.trans r⟩,rfl⟩).trans e

theorem distance_zero {ρ : State (A × B)} :
    sepDistance ρ = 0 ↔ Separable ρ.mat := by
  constructor
  · intro h
    obtain ⟨γ,s,_,_,e⟩ := distance_iff.mp h.le
    have a := sub_eq_zero.mp ((trNorm_eq_zero_iff _).mp (le_antisymm e (trNorm_nonneg _)))
    rwa [a]
  intro h
  obtain ⟨X,_,e⟩ := (distance_minimum ρ).1
  exact le_antisymm (distance_iff.mpr (Approx.exact h)) ((trNorm_nonneg _).trans_eq e)

end ThermalSeparability
