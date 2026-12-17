import Magnets.Signal.Cone

/-! # Each response can be oriented toward a positive real signal -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

lemma evolve_herm {A : Op S.Space} (a : A.IsHermitian) (ht : 0 ≤ t) :
    (flow S.sampler t A).IsHermitian := by
  apply sub_eq_zero.mp
  by_contra h
  obtain ⟨ρ,k⟩ := State.detects h
  obtain ⟨σ,e⟩ := S.exists_output ρ ht
  apply k
  rw [State.mean_diff,State.mean_star,← e,← State.mean_star,a.eq,sub_self]

lemma sign_state {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Op ι}
    (a : A.IsHermitian) {b : ℝ} (p : 0 < b) (q : b ≤ ‖A‖) :
    ∃ ρ : State ι, b / 2 ≤ (ρ.mean A).re ∨ b / 2 ≤ -(ρ.mean A).re := by
  by_contra! h
  have z : ‖A‖ ≤ b/2 := by
    apply norm_of_hermitian_tests a (by positivity)
    intro ρ
    have e : star (ρ.mean A) = ρ.mean A := by rw [← State.mean_star,a.eq]
    have c : ((ρ.mean A).re:ℂ) = ρ.mean A := Complex.ext rfl (Complex.conj_eq_iff_im.mp e).symm
    conv_lhs => rw [← c,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(h ρ).2],(h ρ).1.le⟩
  linarith

variable {x : S.sites}

def Probe.opposite (P : Probe S x) : Probe S x where
  test := -P.test
  reflection := ⟨P.reflection.herm.neg,by rw [neg_mul_neg,P.reflection.square]⟩
  centered := by rw [map_neg,← State.meanMap_apply,map_neg,State.meanMap_apply,P.centered,neg_zero]

lemma Probe.opposite_obs (P : Probe S x) : P.opposite.obs = -P.obs := map_neg _ _

lemma Cone.positive (k : Cone d R J)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (ht : 0 ≤ t) (x : S.sites) :
    ∃ (P : Probe S x) (ρ : State S.Space),
      exp (-J - k.rate*t)/2 ≤ (ρ.mean (flow S.sampler t P.obs)).re := by
  obtain ⟨P⟩ := Probe.exists_at S x
  obtain ⟨ρ,h|h⟩ := sign_state (evolve_herm (S := S) P.refl.herm ht) (exp_pos _)
    (k.signal hr hj P ht)
  · exact ⟨P,ρ,h⟩
  · refine ⟨P.opposite,ρ,?_⟩
    rw [P.opposite_obs,map_neg,← State.meanMap_apply,map_neg,State.meanMap_apply,Complex.neg_re]
    exact h

end Magnets
