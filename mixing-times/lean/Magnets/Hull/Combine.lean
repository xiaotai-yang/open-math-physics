import Magnets.Hull.Cone

/-! # Correlating signs multiplies the admissible perturbation radii -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B X Y : Op μ} {P Q V : Op μ → Prop}

omit [DecidableEq μ] in
lemma Cone.mul (k : ∀ ⦃X Y⦄, P X → Q Y → V (X*Y))
    (h : Cone P A) (g : Cone Q B) : Cone V (A*B) := by
  induction h with
  | gen p =>
    induction g with
    | gen q => exact .gen (k p q)
    | add _ _ i j => rw [Matrix.mul_add];exact i.add j
    | scale _ e i => rw [Matrix.mul_smul];exact i.scale e
  | add _ _ i j => rw [Matrix.add_mul];exact i.add j
  | scale _ e i => rw [Matrix.smul_mul];exact i.scale e

lemma Allows.join (k : ∀ ⦃X Y⦄, Cone P X → Cone Q Y → Cone V (X*Y))
    (h : Allows P r A) (g : Allows Q b B) (p : 0 < r) : Allows V (r*b) (A*B) := by
  intro t e
  have z : |t/r| ≤ b := by rw [abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm];exact e
  have y := (k (h r (le_of_eq (abs_of_pos p))) (g (t/r) z)).avg
    (k (h (-r) (by rw [abs_neg,abs_of_pos p])) (g (-(t/r)) (by rwa [abs_neg])))
  have j : (t:ℂ) = (r:ℂ) * ((t/r:ℝ):ℂ) := by rw [← Complex.ofReal_mul,mul_div_cancel₀ _ p.ne']
  convert y using 1
  rw [j]
  simp only [Complex.ofReal_neg,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,mul_one,one_mul]
  module

omit [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ] in
lemma Cone.tensor {F : Op κ → Prop} {G : Op (μ × κ) → Prop} {Z : Op κ}
    (k : ∀ ⦃X Y⦄, P X → F Y → G (X ⊗ₖ Y)) (h : Cone P A) (g : Cone F Z) :
    Cone G (A ⊗ₖ Z) := by
  induction h with
  | gen p =>
    induction g with
    | gen q => exact .gen (k p q)
    | add _ _ i j => rw [kronecker_add];exact i.add j
    | scale _ e i => rw [kronecker_smul];exact i.scale e
  | add _ _ i j => rw [add_kronecker];exact i.add j
  | scale _ e i => rw [smul_kronecker];exact i.scale e

end Magnets.Lee.Flow
