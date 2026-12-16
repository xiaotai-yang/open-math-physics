import Gibbs.CompactChange.Prediction

/-! # The physical state far from an arbitrary perturbation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma to_reference (q : Q ⊆ H.sites) (h : Diameter H q S δ) (E : Exterior H.sites S) :
    Within (physical H E q) (H.target.onAlgebra (localOp q)) (2*δ) := by
  apply distance_tests
  intro A u k
  rw [physical_mean,State.onAlgebra_mean]
  have t := h E (Exterior.none _ _ 0) A u k
  rwa [Difference,Exterior.none_value,norm_div,Complex.norm_ofNat,
    div_le_iff₀ zero_lt_two,mul_comm δ] at t

def predict_cost (H : Sample d) (I : Region d) (R : ℕ) (J : ℝ) (s : ℕ) :=
  4 * sqrt (recoveryError d R J (cutMass H.sites (hood H.sites I s) H.D) s)

lemma outer_physical (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ H.sites)
    (x : I.Nonempty) (y : Small I (a*s)) (p : 0 ≤ δ) (w : BoundaryAt F (a+4) s δ)
    (E : Exterior H.sites (H.sites \ I)) :
    let q : H.sites \ hood H.sites I (2*s) ⊆ H.sites := sdiff_subset
    Within (physical H E q) (H.target.onAlgebra (localOp q))
      (2*(δ+predict_cost H I R J s)) := by
  let U := hood H.sites I s
  let Q := hood H.sites I (2*s)
  have t : Small (Q \ U) ((a+4)*s) := small_fatten (t := 2) y sdiff_subset
  have j : U ⊆ Q := hood_mono (by omega)
  have l : I ⊆ U := sub_hood i
  have n := layer_small w v p (sdiff_subset.trans (hood_sub : Q ⊆ H.sites)) t
    (subset_sdiff.mpr ⟨sdiff_subset.trans hood_sub,sdiff_disjoint⟩) (I := I)
  exact to_reference _ (outside_diameter b v hood_sub (x.mono l) j hood_sub
    (double_hood (by omega)) l n) E

end CompactChange
end Gibbs
