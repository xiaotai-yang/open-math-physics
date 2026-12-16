import Gibbs.Ordered.Comparison
import Gibbs.Recovery.Distance
import Gibbs.Recovery.LogState

/-! # Passing from a filtered approximation to the desired test -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

lemma hs_op {A r : Op μ} (h : matHsNorm r = 1) : matHsNorm (A*r) ≤ ‖A‖ := by
  exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans_eq (by rw [h,mul_one]; rfl)

lemma lhs_root (ρ : State μ) : matHsNorm (ρ.eval sqrt) = 1 := by
  apply Recovery.hs_one
  rw [ρ.sqrt_hermitian.eq,ρ.sqrt_square,ρ.trace_mat]

lemma hs_change {A B r : Op μ} (h : matHsNorm r = 1) :
    matHsNorm (A*r-B*r) ≤ ‖A-B‖ := by rw [←sub_mul]; exact hs_op h

omit [DecidableEq μ] in
lemma hs_four (A B C D : Op μ) {x y : ℝ} (p : matHsNorm (A-B) ≤ x)
    (q : matHsNorm (C-D) ≤ y) :
    matHsNorm (A-D) ≤ matHsNorm (B-C) + (x+y) :=
  (hs_tri A B D).trans ((add_le_add p
    ((hs_tri B C D).trans (add_le_add le_rfl q))).trans_eq (by ring))

lemma rotate_lip (D : Energy μ) (t : ℝ) (A B : Op μ) :
    ‖D.rotate t A - D.rotate t B‖ ≤ ‖A-B‖ := by
  rw [←show D.rotate t (A-B) = D.rotate t A - D.rotate t B from map_sub _ _ _]
  exact D.rotate_norm _ _

lemma hs_isometry (X : Energy μ) (t : ℝ) (A B : Op μ) :
    matHsNorm (X.rotate t A-X.rotate t B) = matHsNorm (A-B) := by
  rw [←show X.rotate t (A-B) = X.rotate t A-X.rotate t B from map_sub _ _ _,hs_rotate]

theorem change_test {U : Op μ} (u : ‖A-U‖ ≤ ε)
    (h : matHsNorm (X.power (1/2)) = 1) (k : ∀ B, ‖T B‖ ≤ 2*‖B‖) :
    pairCost X D T U t ≤ pairCost X D T A t + 5*ε := by
  have v : ‖U-A‖ ≤ ε := by rwa [norm_sub_rev]
  have d := (hs_change h).trans v
  have e : matHsNorm (T A * X.power (1/2) - T U * X.power (1/2)) ≤ 2*ε := by
    apply (hs_change h).trans
    rw [←map_sub]
    exact (k _).trans (by gcongr)
  have w := (hs_change h).trans ((rotate_lip D t U A).trans v)
  have y : matHsNorm (X.rotate (-t) (A * X.power (1/2)) -
      X.rotate (-t) (U * X.power (1/2))) ≤ ε := by
    rw [hs_isometry,hs_rev]
    exact d
  exact (add_le_add (hs_four _ _ _ _ d e) (hs_four _ _ _ _ w y)).trans_eq
    (by unfold pairCost;ring)

theorem comparison {ρ : State μ} {U : Op μ} (f : ρ.Faithful)
    (h : 0 ≤ δ) (p : controlled D (defectL ρ.spectrumLog D T) A δ)
    (q : controlled D (defectR ρ.spectrumLog D T) A δ) (r : |t| ≤ 1)
    (u : ‖A-U‖ ≤ ε) (k : ∀ B, ‖T B‖ ≤ 2*‖B‖) :
    matHsNorm (U*ρ.eval sqrt-T U*ρ.eval sqrt) +
      matHsNorm (D.rotate t U*ρ.eval sqrt - ρ.spectrumLog.rotate (-t) (U*ρ.eval sqrt))
      ≤ 6*price*δ + 5*ε := by
  have z : matHsNorm (ρ.spectrumLog.power (1/2)) = 1 := by rw [State.log_half f,lhs_root]
  have v := (change_test (D := D) (t := t) u z k).trans
    (add_le_add (pair h p q r) le_rfl)
  rw [pairCost,State.log_half f] at v
  exact v

end Ordered
end Gibbs
