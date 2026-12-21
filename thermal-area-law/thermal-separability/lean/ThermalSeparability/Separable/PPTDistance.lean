import ThermalSeparability.Separable.Minimum
import ThermalSeparability.Receivers.Channels

/-!
# The scalar measurement distance

Taking the supremum over Hermitian PPT tests defines the measurement
norm on Hermitian matrices. The closest separable state is attained
without imposing any marginal constraint in the information lemma.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology

variable {A B U E V F : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq U]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

def pptScores (X : Op (A × B)) := {r : ℝ | ∃ M, Admissible M ∧ r = evaluation M X}
def pptNorm (X : Op (A × B)) := sSup (pptScores X)
def pptDistance (ρ : State (A × B)) :=
  sInf ((fun X => pptNorm (ρ.mat-X)) '' {X | Separable X})

theorem pptScores_zero (X : Op (A × B)) : 0 ∈ pptScores X := by
  refine ⟨0,⟨isHermitian_zero,by simp,?_⟩,?_⟩
  · rw [show pt (0:Op (A × B)) = 0 from rfl,norm_zero];norm_num
  · simp [evaluation]

theorem ppt_le {X : Op (A × B)} {ε : ℝ}
    (h : ∀ M, Admissible M → evaluation M X ≤ ε) : pptNorm X ≤ ε := by
  apply csSup_le ⟨_,pptScores_zero X⟩
  rintro _ ⟨M,hm,rfl⟩
  exact h M hm

theorem ppt_test [Nonempty (A × B)] (X : Op (A × B)) {M : Op (A × B)} (h : Admissible M) :
    evaluation M X ≤ pptNorm X := by
  apply le_csSup _ (show evaluation M X ∈ pptScores X from ⟨M,h,rfl⟩)
  refine ⟨trNorm X,?_⟩
  rintro _ ⟨T,ht,rfl⟩
  exact (le_abs_self _).trans (tr_pair_le X ht.2.1)

theorem ppt_variation [Nonempty (A × B)] (X Y : Op (A × B)) :
    |pptNorm X - pptNorm Y| ≤ trNorm (X-Y) := by
  have aux (Z W : Op (A × B)) : pptNorm Z ≤ trNorm (Z-W) + pptNorm W := by
    apply ppt_le
    intro M h
    have e := (abs_le.mp (tr_pair_le (Z-W) h.2.1)).2
    rw [map_sub] at e
    linarith only [e,ppt_test W h]
  have k := aux Y X
  rw [tr_reverse] at k
  exact abs_le.mpr ⟨by linarith,by linarith only [aux X Y]⟩

theorem ppt_continuous [Nonempty (A × B)] : Continuous (pptNorm (A:=A) (B:=B)) := by
  rw [continuous_iff_continuousAt]
  intro X
  have e : ContinuousAt (fun Y => trNorm (Y-X)) X :=
    trace_norm_continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  rw [ContinuousAt] at e
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have k : trNorm (X-X) < ε := by rwa [(trNorm_eq_zero_iff _).mpr (sub_self _)]
  filter_upwards [e.eventually (gt_mem_nhds k)] with Y h
  rw [Real.dist_eq]
  exact (ppt_variation Y X).trans_lt h

theorem ppt_minimum (ρ : State (A × B)) :
    IsLeast ((fun X => pptNorm (ρ.mat-X)) '' {X | Separable X}) (pptDistance ρ) := by
  letI := nonempty_state ρ
  have ne : {X : Op (A × B) | Separable X}.Nonempty :=
    ⟨_,product_separable (left ρ) (right ρ)⟩
  have c : Continuous (fun X => pptNorm (ρ.mat-X)) :=
    ppt_continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨X,hX,g⟩ := (compact_sep _ _).exists_isMinOn ne c.continuousOn
  have h : IsLeast ((fun Y => pptNorm (ρ.mat-Y)) '' {Y | Separable Y}) (pptNorm (ρ.mat-X)) :=
    ⟨⟨X,hX,rfl⟩,by rintro _ ⟨Y,hY,rfl⟩;exact g hY⟩
  rwa [pptDistance,h.csInf_eq]

theorem ppt_distance_iff {ρ : State (A × B)} {ε : ℝ} :
    pptDistance ρ ≤ ε ↔ PPTApprox ρ ε := by
  letI := nonempty_state ρ
  constructor
  · intro h
    obtain ⟨X,s,e⟩ := (ppt_minimum ρ).1
    obtain ⟨γ,rfl⟩ := Separable.state s
    exact ⟨γ,s,fun _ hM => (ppt_test _ hM).trans (e.trans_le h)⟩
  rintro ⟨γ,s,g⟩
  exact ((ppt_minimum ρ).2 ⟨γ.mat,s,rfl⟩).trans (ppt_le g)

/-- The information-increase estimate with an explicit constant. -/
theorem information_distance (ρ : State ((U × E) × (F × V))) :
    pptDistance (left (ρ.relabel (groupPairs U E F V))) ≤
      (1 + exp 1 + 2*√160) * increase ρ ^ (1/3:ℝ) := by
  apply ppt_distance_iff.mpr
  have k := estimate_increase (orderLabs ρ)
  unfold PPTApprox at k
  rw [order_delta,order_outputs] at k
  exact k

end ThermalSeparability
