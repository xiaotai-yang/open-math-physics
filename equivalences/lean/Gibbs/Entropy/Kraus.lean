import Gibbs.Entropy.DataProcessing

/-!
# Finite Kraus channels

The Schwarz defect is a sum of matrix squares. The input and output spaces
may have different dimensions.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
namespace Kraus
open scoped ComplexOrder
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
  (V : α → Matrix κ ι ℂ)

def apply (A : Op κ) : Op ι := ∑ i, (V i)ᴴ * A * V i

omit [Fintype ι] in
lemma star (A : Op κ) : apply V Aᴴ = (apply V A)ᴴ := by
  simp only [apply,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem defect [DecidableEq ι] (h : ∑ i, (V i)ᴴ * V i = 1) (A : Op κ) :
    apply V (Aᴴ*A) - (apply V A)ᴴ * apply V A =
      ∑ i, (A * V i - V i * apply V A)ᴴ * (A * V i - V i * apply V A) := by
  let T := apply V A
  have e (i : α) : (A * V i - V i * T)ᴴ * (A * V i - V i * T) =
      (V i)ᴴ * (Aᴴ*A) * V i - Tᴴ * ((V i)ᴴ * A * V i) -
      ((V i)ᴴ * Aᴴ * V i) * T + Tᴴ * ((V i)ᴴ * V i) * T := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  change _ = ∑ i, (A * V i - V i * T)ᴴ * (A * V i - V i * T)
  simp only [e, sum_add_distrib, sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, h, mul_one]
  change _ = apply V (Aᴴ*A) - Tᴴ * T - apply V Aᴴ * T + Tᴴ * T
  rw [star, sub_add_cancel]

theorem schwarz [DecidableEq ι] (h : ∑ i, (V i)ᴴ * V i = 1) : Schwarz (apply V) := by
  refine ⟨star V,fun A => ?_⟩
  rw [defect V h]
  exact posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _

theorem entropy [DecidableEq ι] [DecidableEq κ] (h : ∑ i, (V i)ᴴ * V i = 1)
    {ρ σ : State ι} {τ υ : State κ} (p : ρ.Covered σ)
    (f : ∀ X, τ.mean X = ρ.mean (apply V X))
    (g : ∀ X, υ.mean X = σ.mean (apply V X)) :
    τ.Covered υ ∧ τ.entropy υ ≤ ρ.entropy σ :=
  (schwarz V h).data_processing p f g

end Kraus
end Gibbs
