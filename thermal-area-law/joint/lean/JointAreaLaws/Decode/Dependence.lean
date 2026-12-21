import JointAreaLaws.Decode.Marginals
import JointAreaLaws.Plane.Bit

/-! The total correlation pays just once when the information of all
the rows is added. It is bounded by relative entropy to a product. -/
noncomputable section
namespace JointAreaLaws.Decode
open Gibbs Matrix Real Finset Equiv Plane
variable {I X Y : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

def dependence (ρ : State (I → X)) := (∑ i, S (row ρ i)) - S ρ

theorem entropy_split (ρ : State (I → X)) (f : I → State X) (hf : ∀ i,(f i).Faithful) :
    ρ.entropy (ensemble f) = dependence ρ + ∑ i,(row ρ i).entropy (f i) := by
  rw [entropy_ensemble _ _ hf]
  unfold dependence S
  simp only [State.entropy,State.mean_diff,Complex.sub_re,State.log_self,
    sum_sub_distrib,sum_neg_distrib]
  ring

theorem dependence_eq [Nonempty X] {ρ : State (I → X)} (hρ : ρ.Faithful) :
    dependence ρ = ρ.entropy (ensemble (row ρ)) := by
  rw [entropy_split ρ _ (row_faithful hρ)]
  simp

theorem dependence_nn [Nonempty X] {ρ : State (I → X)} (hρ : ρ.Faithful) : 0 ≤ dependence ρ := by
  rw [dependence_eq hρ]
  exact ρ.entropy_nonneg _ (ensemble_faithful (row_faithful hρ))

theorem dependence_le (ρ : State (I → X)) (f : I → State X) (hf : ∀ i,(f i).Faithful) :
    dependence ρ ≤ ρ.entropy (ensemble f) := by
  rw [entropy_split _ _ hf]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => State.entropy_nonneg _ _ (hf _))

theorem flip_dpi [Nonempty X] {ρ σ : State (X × Y)} (hp : ρ.Faithful) (hq : σ.Faithful) :
    (right ρ).entropy (right σ) ≤ ρ.entropy σ := by
  let e := Equiv.prodComm Y X
  have h (τ : State (X × Y)) : (left (τ.relabel e)).mat = (right τ).mat := by
    rw [left_mat,State.relabel_mat,right_mat];rfl
  rw [← State.entropy_congr (h ρ) (h σ),← State.relabel_entropy ρ σ e]
  exact entropy_dpi (fun _ => hp _) (fun _ => hq _)

theorem dependence_relabel (ρ : State (I → X)) (e : Y ≃ X) :
    dependence (ρ.relabel (copies I e)) = dependence ρ := by
  rw [dependence,dependence,S_relabel]
  congr 1
  exact sum_congr rfl fun i _ => (S_congr (row_relabel ρ _ i)).trans (S_relabel _ _)

variable [Nonempty X] [Nonempty Y] {ρ : State (I → X × Y)}

omit [Nonempty X] in
theorem front_faithful (h : ρ.Faithful) : (front ρ).Faithful :=
  faithful_left (ρ := separate ρ) (fun _ => h _)

omit [Nonempty Y] in
theorem back_faithful (h : ρ.Faithful) : (back ρ).Faithful :=
  faithful_right (ρ := separate ρ) (fun _ => h _)

theorem front_dep (h : ρ.Faithful) : dependence (front ρ) ≤ dependence ρ := by
  have hq := ensemble_faithful (row_faithful h)
  have he := entropy_dpi (ρ := separate ρ) (σ := separate (ensemble (row ρ)))
    (fun _ => h _) (fun _ => hq _)
  rw [← front,← front,
    State.entropy_congr (ρ := front ρ) (σ := front ρ) rfl (ensemble_front (row ρ)),
    separate,separate,State.relabel_entropy,← dependence_eq h] at he
  exact (dependence_le _ _ (fun i => faithful_left (row_faithful h i))).trans he

theorem back_dep (h : ρ.Faithful) : dependence (back ρ) ≤ dependence ρ := by
  have hq := ensemble_faithful (row_faithful h)
  have he := flip_dpi (ρ := separate ρ) (σ := separate (ensemble (row ρ)))
    (fun _ => h _) (fun _ => hq _)
  rw [← back,← back,
    State.entropy_congr (ρ := back ρ) (σ := back ρ) rfl (ensemble_back (row ρ)),
    separate,separate,State.relabel_entropy,← dependence_eq h] at he
  exact (dependence_le _ _ (fun i => faithful_right (row_faithful h i))).trans he

omit [Nonempty X] [Nonempty Y] in
theorem entropy_front (ρ : State (I → X × Y)) :
    S (front ρ) = (∑ i, S (left (row ρ i))) - dependence (front ρ) := by
  unfold dependence
  simp_rw [S_congr (row_front ρ _)]
  ring

omit [Nonempty X] [Nonempty Y] in
theorem entropy_back (ρ : State (I → X × Y)) :
    S (back ρ) = (∑ i, S (right (row ρ i))) - dependence (back ρ) := by
  unfold dependence
  simp_rw [S_congr (row_back ρ _)]
  ring

end JointAreaLaws.Decode
