import Gibbs.Tables.Spatial
import Gibbs.Peierls.Zeros

/-! # From diagonal interaction tables to finite classical sums -/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma sum_diagonal {κ : Type*} (s : Finset κ) (v : κ → ι → ℂ) :
    ∑ k ∈ s, diagonal (v k) = diagonal (fun i => ∑ k ∈ s, v k i) := by
  ext i j : 1
  by_cases h : i = j
  · subst j; simp [Matrix.sum_apply]
  simp [Matrix.sum_apply,diagonal_apply_ne _ h]

omit [Fintype ι] in
lemma real_diagonal (v : ι → ℝ) : (diagonal fun i => (v i:ℂ)).IsHermitian := by
  rw [IsHermitian,diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal _

lemma norm_diagonal_bound {v : ι → ℂ} {a : ℝ} (p : 0 ≤ a) (u : ∀ i, ‖v i‖ ≤ a) :
    ‖diagonal v‖ ≤ a := by
  rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg p]
  exact u

lemma localOp_diagonal {α : Type*} [DecidableEq α] {X Λ : Finset α} (u : X ⊆ Λ)
    (v : Bits X → ℂ) :
    localOp u (diagonal v) = diagonal (fun s => v (selectBits u s)) := by
  classical
  ext s t : 1
  rw [localOp_entry]
  by_cases h : s = t
  · subst t
    rw [if_pos ((rest_eq_iff X s s).mp rfl),diagonal_apply_eq,diagonal_apply_eq]
  rw [diagonal_apply_ne _ h]
  split
  next e =>
    apply diagonal_apply_ne
    intro b
    exact h ((split u).injective (Prod.ext b ((rest_eq_iff X s t).mpr e)))
  next => rfl

lemma exp_diagonal_eq (v : ι → ℂ) :
    NormedSpace.exp (-diagonal v) = diagonal (fun i => Complex.exp (-v i)) := by
  rw [diagonal_neg,Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Pi.coe_exp,Complex.exp_eq_exp_ℂ]

lemma partition_diagonal (v : ι → ℂ) :
    partition (diagonal v) = ∑ i, Complex.exp (-v i) := by
  rw [partition,exp_diagonal_eq,trace_diagonal]

namespace Peierls
variable {n : ℕ} {f : ι → Spins n} [Nonempty ι] {D : Energy ι}

def plane (f : ι → Spins n) : Op ι := diagonal fun i => (energy (f i):ℂ)

omit [Nonempty ι] in
lemma boltzmann_eq (f : ι → Spins n) :
    NormedSpace.exp (-plane f) = diagonal (fun i => (weight (f i):ℂ)) := by
  rw [plane,exp_diagonal_eq]
  congr 1
  funext i
  rw [weight_eq,Complex.ofReal_exp,Complex.ofReal_neg]
  rfl

theorem target_mean (h : D.mat = plane f) (a : Spins n → ℝ) :
    D.gibbs.mean (diagonal fun i => (a (f i):ℂ)) = (avg f a:ℂ) := by
  have z : (D.Z:ℂ) = (mass f:ℂ) := by
    rw [← D.partition_mat,partition,h,boltzmann_eq,trace_diagonal,mass,Complex.ofReal_sum]
  rw [avg,Complex.ofReal_div,← z,eq_div_iff (Complex.ofReal_ne_zero.mpr D.Z_pos.ne'),
    mul_comm,State.mean,← smul_eq_mul,← trace_smul,← Matrix.smul_mul,D.boltzmann,h,
    boltzmann_eq,diagonal_mul_diagonal,trace_diagonal,raw,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => (Complex.ofReal_mul _ _).symm

end Peierls
end Gibbs
