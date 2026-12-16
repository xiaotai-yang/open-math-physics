import Gibbs.LevelExclusion.Comparison

/-! # Two nearby block levels force energy on a fixed patch -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LevelExclusion
open CkgGap Double Rotation Detector Threshold Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site d} {U V : Op H.Space}
variable {W : Op H.Space} {i : I ⊆ H.sites}

structure Responds (H : Sample d) (S : Region d) (i : I ⊆ H.sites)
    (U V : Op H.Space) (a : ℝ) : Prop where
  psd : U.PosSemidef
  inner : ‖U‖ ≤ 1
  outer : ‖V‖ ≤ 1
  low : wt H.target U ≤ (a/8)^2
  support : Supported I U
  compare : ∀ E : Exterior H.sites S, wt (changed H E) V ≤ 2*a →
    Within (reduce i (changed H E)) (reduce i H.target) (1/64)

def UnitBound (H : Sample d) (S : Region d) (U V : Op H.Space) (a M : ℝ) :=
  ∀ W : Op H.Space, trace (Wᴴ*W) = 1 →
  (a/4)^2 ≤ matHsNorm (center a U * W)^2 + matHsNorm (center a V * W)^2 +
    M * Rows.patch H.energy S W

lemma Responds.alternative (j : Responds H S i U V a)
    (u : 0 < a) (v : a ≤ 1/4) (l : trace (Wᴴ*W) = 1)
    (E : Exterior H.sites S) (h : Within (physical W l) (changed H E) (a/4))
    (k : matHsNorm (center a V * W) ≤ a/4) : a/4 ≤ matHsNorm (center a U * W) := by
  have m := LevelExclusion.outer h j.outer a
  rw [norm] at m
  have z := (j.compare E (by linarith)).symm.trans (reduced h.symm i)
  have t := separate i (z.relax (by linarith)) j.support j.psd j.inner u j.low
  rwa [norm] at t

lemma unitBound (w : Bounds F R J) (n : ℕ) (u : 0 < a) (v : a ≤ 1/4) :
    ∃ M : ℝ, 0 < M ∧ ∀ H ∈ F, ∀ S : Region d, S ⊆ H.sites → S.card ≤ n →
      ∀ (I : Region d) (i : I ⊆ H.sites) (U V : Op H.Space),
        Responds H S i U V a → UnitBound H S U V a M := by
  obtain ⟨b,p,k⟩ := uniform w n (show 0 < a/4 by positivity)
  let M := (a/4)^2/b
  have m : 0 < M := by unfold M;positivity
  refine ⟨M,m,?_⟩
  intro H j S i y I o U V l W z
  rcases le_total (Rows.patch H.energy S W) b with h|h
  · obtain ⟨E,f⟩ := k H j S i y W z h
    apply le_add_of_le_of_nonneg _ (mul_nonneg m.le (Rows.patch_nonneg _ _ _))
    rcases le_total (matHsNorm (center a V * W)) (a/4) with q|q
    · exact le_add_of_le_of_nonneg
        (pow_le_pow_left₀ (by positivity) (l.alternative u v z E f q) _) (sq_nonneg _)
    exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (by positivity) q _)
  apply le_add_of_nonneg_of_le (by positivity)
  exact ((div_le_iff₀ p).mp (le_refl M)).trans (mul_le_mul_of_nonneg_left h m.le)

end Gibbs.LevelExclusion
