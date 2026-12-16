import Gibbs.Rotation.Expansion

/-! # Evaluate linear corrections in the vacuum -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma local_norm {μ ι : Type} [Fintype μ] [Fintype ι] [DecidableEq μ] [DecidableEq ι]
    [Nonempty μ] (f : Op ι →⋆ₐ[ℂ] Op μ) (X : Op ι) : ‖X‖ ≤ ‖f X‖ := by
  have a : (f (Xᴴ*X)).IsHermitian := embed_hermitian _
    (posSemidef_conjTranspose_mul_self _).isHermitian
  have h := norm_of f a
  rw [map_mul,embed_star,l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self] at h
  exact le_of_sq_le_sq (by simpa only [sq] using h) (norm_nonneg _)

lemma on_region (j : Local D i A) (l : v.loss ρ i ≤ η) :
    ‖ρ.mean A - (v.state Λ).mean A‖ ≤ 4 * sqrt η * ‖A‖ := by
  obtain ⟨X,rfl⟩ := j
  have e := (Register.Vacuum.distance l).tests X
  rw [← same_tests (v.read i) X,State.onAlgebra_mean,State.onAlgebra_mean] at e
  exact e.trans (mul_le_mul_of_nonneg_left (local_norm _ X) (by positivity))

lemma Run.linear_mean (h : Run D Λ z b δ P U) (j : Local D i A)
    (l : v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ η) :
    ‖ρ.mean (∑ p ∈ P, first (b p) A) - ∑ p ∈ P, (v.state Λ).mean (first (b p) A)‖ ≤
      (touches Λ z P I).card * (4*sqrt η * (2*δ*‖A‖)) := by
  induction h with
  | start => simp [touches,State.mean_zero]
  | @step p P U V m h t a g k =>
    rw [sum_insert m,sum_insert m,State.mean_add,add_sub_add_comm]
    by_cases w : Disjoint I (wide Λ z p)
    · have e : first (b p) A = 0 := sub_eq_zero.mpr (a.commutes j w.symm).eq
      rwa [e,State.mean_zero,State.mean_zero,sub_zero,zero_add,no_touch w]
    rw [yes_touch w m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    have e := (on_region (first_local a j w) l).trans
      (mul_le_mul_of_nonneg_left (first_norm t.coeff A) (by positivity))
    exact (norm_add_le _ _).trans (add_le_add k e)

def price (d M : ℕ) (δ η : ℝ) :=
  (count d M:ℝ) * (cost d M * δ^2 + 8 * sqrt η * δ)

theorem Run.linear (h : Run D Λ z b δ P U) (j : Local D i A)
    (x : 0 < z) (k : Small I (M*z)) (s : 0 ≤ δ)
    (l : v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ η) :
    ‖ρ.mean (act U A) - ρ.mean A - ∑ p ∈ P, (v.state Λ).mean (first (b p) A)‖ ≤
      price d M δ η * ‖A‖ := by
  have t := (ρ.mean_bound _).trans (h.error j x k)
  rw [State.mean_diff,State.mean_diff] at t
  have u := (h.linear_mean j l).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (touches Λ z P I).card ≤ count d M from touch_card x k))
    (by positivity))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add t u).trans (le_of_eq (by unfold price; ring)))

end Rotation
end Gibbs
