import Gibbs.CompactChange.Geometry

/-! # Predict from the first full layer around a compact change -/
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

lemma predict_out (b : Bounds F R J) (v : H ∈ F) (u : U ⊆ H.sites)
    (x : U.Nonempty) (i : U ⊆ Q) (q : Q ⊆ H.sites)
    (k : hood H.sites U s ⊆ Q) (B C : Exterior H.sites (H.sites \ U)) :
    prediction H B C ((sdiff_subset : Q \ U ⊆ Q).trans q)
      (4 * sqrt (recoveryError d R J (cutMass H.sites U H.D) s)) := by
  have z := sdiff_sdiff_eq_self u
  have j : H.sites \ (H.sites \ U) ⊆ Q := z.symm ▸ i
  have t := predict b v sdiff_subset (show (H.sites \ (H.sites \ U)).Nonempty by rwa [z])
    j q (r := s) (by rwa [z]) B C
  rwa [z,outer_cut u] at t

lemma outside_diameter (b : Bounds F R J) (v : H ∈ F) (u : U ⊆ H.sites)
    (x : U.Nonempty) (i : U ⊆ Q) (q : Q ⊆ H.sites)
    (k : hood H.sites U s ⊆ Q) (h : I ⊆ U)
    (t : Diameter H ((sdiff_subset : Q \ U ⊆ Q).trans q) (H.sites \ I) δ) :
    Diameter H (sdiff_subset : H.sites \ Q ⊆ H.sites) (H.sites \ I)
      (δ + 4 * sqrt (recoveryError d R J (cutMass H.sites U H.D) s)) := by
  intro B C
  apply (shrunk (complement h) sdiff_subset).mp
  exact transfer (predict_out b v u x i q k _ _)
    ((shrunk (complement h) sdiff_subset).mpr (t B C)) (complement i)
    (sdiff_disjoint.mono_right sdiff_subset)

end CompactChange
end Gibbs
