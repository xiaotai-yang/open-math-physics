import Magnets.Block.Rotate
import Magnets.Lee.Bridge

/-! # Reality of the Gibbs matrix for a real Hamiltonian -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Lee
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}

variable {u : Chiral.Gate μ}

omit [DecidableEq μ] [Fintype μ] in
lemma Plain.star (h : Plain A) : Plain Aᴴ := by
  intro i j
  simp [h _ _]

omit [DecidableEq μ] [Fintype μ] in
lemma Plain.neg (h : Plain A) : Plain (-A) := by
  intro i j
  simp [h _ _]

omit [DecidableEq μ] [Fintype μ] in
lemma Plain.sum {ι : Type*} (s : Finset ι) {f : ι → Op μ} (h : ∀ i ∈ s, Plain (f i)) :
    Plain (∑ i ∈ s, f i) := by
  intro i j
  simp only [Matrix.sum_apply,map_sum]
  exact sum_congr rfl (fun k m => h k m i j)

lemma Plain.pow (h : Plain A) (n : ℕ) : Plain (A^n) := by
  induction n with
  | zero => rw [pow_zero];exact one
  | succ n ih => rw [pow_succ];exact ih.mul h

lemma Plain.exp (h : Plain A) : Plain (NormedSpace.exp A) := by
  apply Plain.isClosed.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A)
  apply Filter.Eventually.of_forall
  intro s
  apply Plain.sum
  intro i _
  rw [←Complex.coe_smul]
  exact (h.pow i).scale _

lemma Plain.turn (h : Plain A) (k : Plain u.val) : Plain (Chiral.turn u A) :=
  (k.mul h).mul k.star

lemma Plain.gibbs [Nonempty μ] (h : Plain D.mat) : Plain D.gibbs.mat := by
  have p := h.neg.exp.scale D.Z⁻¹
  rw [←D.boltzmann,Complex.ofReal_inv,inv_smul_smul₀ (by exact_mod_cast D.Z_pos.ne')] at p
  exact p

end Lee
end Magnets
