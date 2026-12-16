import Gibbs.LevelExclusion.Physical

/-! # An arbitrarily accurate physical marginal for each fixed support size -/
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

lemma uniform (l : Bounds F R J) (n : ℕ) (v : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ H ∈ F, ∀ S : Region d, S ⊆ H.sites → S.card ≤ n →
    ∀ (Z : Op H.Space) (h : trace (Zᴴ*Z) = 1), Rows.patch H.energy S Z ≤ b →
    ∃ E : Exterior H.sites S, Within (physical Z h) (changed H E) δ := by
  have p : ∀ᶠ m : ℕ in atTop, exp (-(m:ℝ)) < δ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds v)
  obtain ⟨m,q,k,r⟩ := (p.and ((eventually_ge_atTop n).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Rows.minimum d R J 1))))).exists
  refine ⟨exp (-Rows.energyRate d R J 1 * (m:ℝ)^2),exp_pos _,?_⟩
  intro H j S i y Z h t
  have a := Rows.local_equilibrium zero_le_one l.nonneg r i (y.trans k)
    H.energy_mat (l.range _ j) (l.incident _ j) h t
  rw [neg_one_mul] at a
  obtain ⟨E,g⟩ := compare (H:=H) a
  exact ⟨E,g.relax q.le⟩

lemma reduced {ρ σ : State (Bits Λ)} (j : Within ρ σ δ) (k : I ⊆ Λ) :
    Within (reduce k ρ) (reduce k σ) δ := by
  rw [Within,←State.tests_iff]
  intro X
  rw [reduce_mean,reduce_mean]
  exact (j.tests _).trans (mul_le_mul_of_nonneg_left (localOp_norm _ _) j.nonneg)

lemma outer (g : Within σ τ δ) (h : ‖B‖ ≤ 1) (a : ℝ) :
    wt τ B ≤ a + amp σ (center a B) + δ := by
  have l := (Complex.re_le_norm _).trans ((g.symm.tests B).trans
    (mul_le_of_le_one_right g.nonneg h))
  have e := (Complex.re_le_norm _).trans (Detector.value σ (center a B))
  rw [Complex.sub_re] at l
  rw [center,State.mean_diff,State.mean_smul,State.mean_one,mul_one,Complex.sub_re,
    Complex.ofReal_re] at e
  unfold wt
  unfold center
  linarith

end Gibbs.LevelExclusion
