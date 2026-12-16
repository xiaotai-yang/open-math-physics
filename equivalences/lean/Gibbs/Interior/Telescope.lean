import Gibbs.Interior.Layers

/-! # A finite telescope estimates the signed error on the inner region -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}

lemma telescope (g : ∀ z ∈ I, Around v (Z z) z M a e) (p : Admissible d M a e)
    (i : I ⊆ S) (j : hood Λ I r ⊆ S) (k : M ≤ r) (ω : State (D.V Λ)) :
    ∑ x ∈ I, wt ω (Z x) ≤ 1/2 * mass v ω S + I.card * (4*e r) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le k
  have h (x : Site d) (u : x ∈ I) :
      wt ω (Z x) - wt ω (cut v (Z x) (each Λ (M+n) x)) ≤ 4*e (M+n) := by
    rw [wt,wt,←Complex.sub_re,←State.mean_diff]
    exact (Complex.re_le_norm _).trans ((ω.mean_bound _).trans ((g x u).tail k))
  have t := sum_le_sum h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at t
  have y := layers g p i j ω
  unfold partialSum at y
  linarith

lemma mass_le (v : Vacuum D) (ω : State (D.V Λ)) (I : Region d) :
    mass v ω I ≤ I.card := by
  apply le_trans _ (show (∑ _ ∈ I, (1:ℝ)) ≤ I.card by simp)
  exact sum_le_sum fun _ _ => (Complex.re_le_norm _).trans
    ((ω.mean_bound _).trans (miss_proj _ _ _).bound)

end Gibbs.Interior
