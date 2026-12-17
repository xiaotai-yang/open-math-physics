import Magnets.Cut.Rate

/-!
# Cutting and restoring a group of bonds

No differentiability of eigenvectors is assumed. Only the matrix of
the energy is required to be affine in the interpolation parameter.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}

lemma normal (D : Energy (Bits Λ)) (t : ℝ) :
    value (flow (-D.mat) (1-t) * flow (-D.mat) t) = D.Z := by
  rw [flow_energy,flow_energy,combine D (show 1-t+t=1 by ring)]
  have h := av_unit D
  rwa [av,div_eq_one_iff_eq D.Z_pos.ne'] at h

lemma corr_read (D : Energy (Bits Λ)) (s : Site 2 → ℝ) (x y : Λ) (t : ℝ) :
    observe (plus s x) (minus s y) (-D.mat) t = -corr D s x y t := by
  rw [observe,readout,normal,flow_energy,flow_energy,corr,g,neg_neg,av]

theorem comparison (F : ℝ → Energy (Bits Λ))
    (aff : ∀ r ∈ Set.Icc (0:ℝ) 1, -(F r).mat = H+r • W)
    (fix : ∀ r ∈ Set.Icc (0:ℝ) 1, Fixed (F r).mat)
    (k : ∀ r ∈ Set.Icc (0:ℝ) 1, Controlled (F r) s x y W K)
    (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    |corr (F 1) s x y t - corr (F 0) s x y t| ≤ K := by
  have e : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have l : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have w : W = (F 0).mat - (F 1).mat := by
    have g := aff _ e
    have f := aff _ l
    rw [show (0:ℝ) • W = 0 from zero_smul _ _,add_zero] at g
    rw [show (1:ℝ) • W = W from one_smul _ _] at f
    rw [sub_eq_add_neg,f,← g];abel
  have a : Fixed W := by
    rw [w]
    exact ⟨(fix _ e).high.sub_right (fix _ l).high,(fix _ e).raise.sub_right (fix _ l).raise⟩
  have b : W.IsHermitian := by rw [w];exact (F 0).hermitian.sub (F 1).hermitian
  let f := fun r : ℝ => observe (plus s x) (minus s y) (H+r • W) t
  let u := fun r : ℝ => changeRate (plus s x) (minus s y) (H+r • W) W t (F r).Z
  have d (r : ℝ) (m : r ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (u r) r :=
    observe_deriv _ _ _ _ _ r (by rw [← aff _ m,normal]) (F r).Z_pos
  have v (r : ℝ) (m : r ∈ Set.Icc (0:ℝ) 1) : ‖u r‖ ≤ K := by
    unfold u
    rw [Real.norm_eq_abs,← aff _ m]
    exact (k _ m).rate (fix _ m) a b h
  have g := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r m => (d r m).hasDerivWithinAt)
    (fun r m => v r ⟨m.1,m.2.le⟩) 1 l
  unfold f at g
  rw [← aff _ l,← aff _ e,corr_read,corr_read,Real.norm_eq_abs,← neg_sub',abs_neg,
    sub_zero,mul_one] at g
  exact g

end Magnets.Lee
