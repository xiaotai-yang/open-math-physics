import Gibbs.LevelExclusion.Local

/-! # Keep the whole physical marginal in local equilibrium -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LevelExclusion
open CkgGap Double Rotation Detector Threshold Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site d} {U V : Op H.Space}

variable {W : Op H.Space} {K : Energy H.Space}

lemma marginal [Nonempty ι] (l : trace (Zᴴ*Z) = 1) (e : Op ι →⋆ₐ[ℂ] Op μ)
    (h : Within (Copy.part Z l e) (Recovery.canonical ρ e) δ) :
    Within (physical Z l) ρ δ := by
  rw [Within,←State.tests_iff]
  intro A
  have w := (h.tests (leftOp μ ι A)).trans
    (mul_le_mul_of_nonneg_left (embed_norm _ _) h.nonneg)
  rw [left_test,←Copy.part_vector l e,←Recovery.canonical_vector ρ e,
    Recovery.act_tensor,Recovery.act_tensor,transpose_one,map_one,Matrix.mul_one,
    Matrix.mul_one] at w
  have k := pairing ρ 1 A
  rw [conjTranspose_one,one_mul,one_mul] at k
  rw [read,k]
  exact w

lemma value (m : Central S (K.mat-H.energy.mat)) (A : Op H.Space) :
    (changed H (Direct.change m)).mean A = K.gibbs.mean A := by
  let B := Energy.ofHermitian (0 : Op (Bath (Direct.change m).m)) isHermitian_zero
  have e : ((Direct.change m).energy H.energy).mat = (K.pair B).mat := by
    rw [Exterior.energy_mat,Energy.pair_mat,
      show B.mat = 0 from Energy.ofHermitian_mat _ _,kronecker_zero,add_zero]
    change leftOp H.Space (Bath 0) H.energy.mat +
      leftOp H.Space (Bath 0) (K.mat-H.energy.mat) = leftOp H.Space (Bath 0) K.mat
    rw [←map_add,add_sub_cancel]
  rw [changed_mean,Exterior.value,(K.pair B).mean_eq_of_mat_eq e,
    Energy.pair_gibbs,State.prod_mean,State.mean_one,mul_one]

lemma compare {i : S ⊆ H.sites} {l : trace (Wᴴ*W) = 1}
    (a : Copy.Comparison H.energy W l i δ) :
    ∃ E : Exterior H.sites S, Within (physical W l) (changed H E) δ := by
  obtain ⟨K,n,h⟩ := a
  refine ⟨Direct.change n,?_⟩
  rw [Within,←State.tests_iff]
  intro A
  rw [value]
  exact (marginal l (localOp i) h).tests A

end Gibbs.LevelExclusion
