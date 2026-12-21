import JointAreaLaws.Support
import JointAreaLaws.Paths
import JointAreaLaws.Statements

/-! The full high-temperature branch of Theorem 1 with an explicit constant. -/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs Matrix Finset Real
open scoped Kronecker Matrix.Norms.L2Operator

variable {D d R : ℕ} {b : ℝ} (Λ : Box D d)

/-- Prepare the product of the two actual marginals in the original basis. -/
def decouple (ρ : State Λ.Config) (A : Λ.Region) :=
  (independent (Λ.onCut A ρ)).relabel (Λ.split A).symm

theorem decouple_mean (ρ : State Λ.Config) (A : Λ.Region) (X : Op Λ.Config) :
    (Λ.decouple ρ A).mean X = (independent (Λ.onCut A ρ)).mean (Λ.across A X) := by
  have h := (independent (Λ.onCut A ρ)).relabel_mean (Λ.split A).symm (Λ.across A X)
  simpa [decouple, across, submatrix_submatrix] using h

theorem decouple_local (ρ : State Λ.Config) {A Z : Λ.Region} {X : Op Λ.Config}
    (hs : Λ.Supported Z X) (h : Z ⊆ A ∨ Z ⊆ Aᶜ) :
    (Λ.decouple ρ A).mean X = ρ.mean X := by
  rw [decouple_mean, ← ρ.relabel_mean (Λ.split A) X]
  change (independent (Λ.onCut A ρ)).mean (Λ.across A X) =
    (Λ.onCut A ρ).mean (Λ.across A X)
  rcases h with h|h
  · obtain ⟨L,hl⟩ := Λ.across_left hs h
    rw [hl,independent,State.prod_mean,State.mean_one,mul_one,left_mean]
  · obtain ⟨L,hl⟩ := Λ.across_right hs h
    rw [hl,independent,State.prod_mean,State.mean_one,one_mul,right_mean]

theorem decouple_entropy (ρ : State Λ.Config) (A : Λ.Region) :
    S (Λ.decouple ρ A) = S ρ + Λ.mi ρ A := by
  rw [decouple, S_relabel, independent, S_prod, mi, mutualInfo, onCut, S_relabel]
  ring

theorem variational (ρ : State Λ.Config) (A : Λ.Region) (H : Λ.Local R b) :
    Λ.mi ρ A ≤ ρ.entropy H.σ + ((Λ.decouple ρ A).mean H.E.mat - ρ.mean H.E.mat).re := by
  have k := (Λ.decouple ρ A).entropy_nonneg H.σ H.E.faithful
  rw [H.excess, decouple_entropy, Complex.sub_re] at k
  rw [H.excess, Complex.sub_re, Complex.sub_re]
  linarith

namespace Local
variable {Λ} (H : Λ.Local R b)

theorem boundary_charge (ρ : State Λ.Config) (A Z : Λ.Region) :
    ((Λ.decouple ρ A).mean (H.term Z) - ρ.mean (H.term Z)).re ≤
      2 * ∑ x ∈ Λ.collar A R, if x ∈ Z then ‖H.term Z‖ else 0 := by
  by_cases h : Z ⊆ A ∨ Z ⊆ Aᶜ
  · rw [Λ.decouple_local ρ (H.support Z) h, sub_self, Complex.zero_re]
    positivity
  by_cases hz : H.term Z = 0
  · simp [hz]
  obtain ⟨hl,hr⟩ := not_or.mp h
  obtain ⟨x,hx,hxz⟩ := Λ.crossing_hits_collar (H.range Z hz) hl hr
  have hle : ‖H.term Z‖ ≤ ∑ y ∈ Λ.collar A R, if y ∈ Z then ‖H.term Z‖ else 0 := by
    simpa only [if_pos hxz] using single_le_sum
      (f := fun y => if y ∈ Z then ‖H.term Z‖ else 0) (fun _ _ => by positivity) hx
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (((Λ.decouple ρ A).mean_bound _).trans hle) ((ρ.mean_bound _).trans hle)

theorem cost_collar (ρ : State Λ.Config) (A : Λ.Region) :
    ((Λ.decouple ρ A).mean H.E.mat - ρ.mean H.E.mat).re ≤ 2 * (Λ.collar A R).card * b := by
  rw [H.total]
  simp only [State.mean, Matrix.mul_sum, trace_sum, ← sum_sub_distrib, Complex.re_sum]
  apply (sum_le_sum (s := univ) (fun Z _ => H.boundary_charge ρ A Z)).trans
  rw [← Finset.mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _x ∈ Λ.collar A R, b := by
      refine sum_le_sum fun x _ => ?_
      simpa only [sum_filter] using H.strength x
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem linear_mi (hb : 0 ≤ b) (ρ : State Λ.Config) (A : Λ.Region) :
    Λ.mi ρ A ≤ ρ.entropy H.σ + (2 * (2*(R:ℝ)+1)^D) * Λ.boundary A * b := by
  have hc : ((Λ.collar A R).card : ℝ) ≤ Λ.boundary A * (2*(R:ℝ)+1)^D := by
    exact_mod_cast Λ.collar_card A R
  refine (Λ.variational ρ A H).trans (add_le_add le_rfl ((H.cost_collar ρ A).trans ?_))
  apply mul_le_mul_of_nonneg_right _ hb
  linarith

theorem high_temperature_mi (hb : 0 ≤ b) (h1 : b ≤ 1)
    (ρ : State Λ.Config) (A : Λ.Region) :
    Λ.mi ρ A ≤ ρ.entropy H.σ + (2 * (2*(R:ℝ)+1)^D) * Λ.boundary A * scale b := by
  have he : b ≤ √b := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hb]
    nlinarith
  rw [scale,min_eq_left he]
  exact H.linear_mi hb ρ A

end Local
end JointAreaLaws.Box
