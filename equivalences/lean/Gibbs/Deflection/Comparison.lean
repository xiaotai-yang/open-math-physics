import Gibbs.Deflection.Lists

/-! # Compare two defects including a reflected frequency -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

variable (U V W : Modes μ)

def bill (t u : ℝ) := matHsNorm (frequency U t u)^2

omit [DecidableEq μ] in
lemma reflected (f : ℝ → ℝ) (e : f = id ∨ f = fun u => -1-u) (t : ℝ) :
    Integrable (fun u => bill U t (f u)) ∧ (∫ u, bill U t (f u)) = innerCost U.ν U.part t := by
  rcases e with rfl|rfl
  · exact ⟨Rows.square_finite _ _ _,rfl⟩
  exact ⟨(Rows.square_finite _ _ _).comp_sub_left _,
    integral_sub_left_eq_self (bill U t) volume _⟩

omit [DecidableEq μ] in
lemma compare_inner (f : ℝ → ℝ) (e : f = id ∨ f = fun u => -1-u) (L : ℝ) (t : ℝ)
    (h : ∀ u, matHsNorm (frequency U t u) ≤ matHsNorm (frequency V t u) +
      L * matHsNorm (frequency W t (f u))) :
    innerCost U.ν U.part t ≤ 2 * (innerCost V.ν V.part t + L^2*innerCost W.ν W.part t) := by
  obtain ⟨y,z⟩ := reflected W f e t
  change (∫ u, bill U t u) ≤ _
  have g : Integrable (bill V t) := Rows.square_finite _ _ _
  rw [←z,←integral_const_mul]
  change _ ≤ 2 * ((∫ u, bill V t u) + _)
  rw [←integral_add g (y.const_mul _),←integral_const_mul]
  refine integral_mono (Rows.square_finite _ _ _) ((g.add (y.const_mul _)).const_mul _) ?_
  intro u
  change bill U t u ≤ 2*(bill V t u + L^2*bill W t (f u))
  unfold bill
  apply (pow_le_pow_left₀ (matHsNorm_nonneg _) (h u) 2).trans
  linarith only [sq_nonneg (matHsNorm (frequency V t u) - L*matHsNorm (frequency W t (f u)))]

omit [DecidableEq μ] in
theorem compare (f : ℝ → ℝ) (e : f = id ∨ f = fun u => -1-u) (L : ℝ)
    (h : ∀ t u, matHsNorm (frequency U t u) ≤ matHsNorm (frequency V t u) +
      L * matHsNorm (frequency W t (f u))) :
    cost U.ν U.part ≤ 2 * (cost V.ν V.part + L^2*cost W.ν W.part) := by
  have p := cost_finite V.ν V.part
  have q := (cost_finite W.ν W.part).const_mul (L^2)
  rw [cost,cost,cost,←integral_const_mul,←integral_add p q,←integral_const_mul]
  refine integral_mono (cost_finite _ _) ((p.add q).const_mul _) ?_
  intro t
  apply (mul_le_mul_of_nonneg_left (compare_inner U V W f e L t (h t))
    (Rows.density_pos t).le).trans_eq
  ring

end Gibbs.Deflection
