import Gibbs.Direct.Test

/-! # The local quadratic inequality with an explicit multiplier -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}
variable {η : ℝ} {L : Op (Block H)}

theorem quadratic (g : insensitive H i r δ) (p : 0 ≤ η) (u : Test H i L η)
    (h : RangeOn H.sites H.D R) (k : Incident H.sites H.D J) (j : 0 ≤ J)
    (l : (hood H.sites I r).card ≤ n) (b : Rows.minimum d R J 1 ≤ n) :
    Cap (penalty H (hood H.sites I r) L (weight d R J n))
      (exp (-(n:ℝ))+δ+2*η) := by
  apply cap (penalty_herm u.1 _ _)
  intro ω y
  obtain ⟨Z,t,w⟩ := pure_amplitude y
  rw [wt_penalty w]
  have q : 0 < weight d R J n := exp_pos _
  by_cases m : Rows.patch H.energy (hood H.sites I r) Z ≤
      exp (-Rows.energyRate d R J 1 * (n:ℝ)^2)
  · have z := Rows.local_equilibrium zero_le_one j b hood_sub l H.energy_mat h k t m
    rw [neg_one_mul] at z
    exact (sub_le_self _ (mul_nonneg q.le (Rows.patch_nonneg _ _ _))).trans
      (u.small (compare_inner i t w z g))
  have d₀ := (g (Exterior.none _ _ 0)).nonneg
  have a := (Complex.re_le_norm _).trans ((ω.mean_bound L).trans u.2.1)
  have s : 1 ≤ weight d R J n*Rows.patch H.energy (hood H.sites I r) Z := by
    rw [neg_mul,exp_neg] at m
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ q).mp (le_of_not_ge m)
  unfold wt
  linarith [exp_pos (-(n:ℝ))]

end Direct
end Gibbs
