import Gibbs.SpatialGradient.Kernel
import Gibbs.LocalAverage.Counting

/-! # Averaging the kernel preserves both bounds on sums -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}
open LocalAverage
variable {k : Kernel d} {f : Site d → Op H.Space} {σ : State H.Space}

lemma Kernel.av_row (k : Kernel d) (r : ℕ) (x : Site d) (Q : Region d) :
    ∑ y ∈ Q, av r (k.entry x) y ≤ 1 := by
  let S := Q.biUnion (fun y => ball y r)
  have h : Covers S Q r := fun y i z j => mem_biUnion.mpr ⟨y,i,j⟩
  exact (upper h (k.nonneg x)).trans (k.row x S)

lemma Kernel.av_col (k : Kernel d) (r : ℕ) (y : Site d) (Q : Region d) :
    ∑ x ∈ Q, av r (k.entry x) y ≤ 1 := by
  unfold av
  rw [←Finset.sum_div,sum_comm,div_le_iff₀ (vol_pos _ _),one_mul]
  apply (sum_le_sum (s:=ball y r) (fun j _ => k.column j Q)).trans_eq
  rw [sum_const,nsmul_eq_mul,volume,mul_one]

def Kernel.mean (k : Kernel d) (r : ℕ) : Kernel d :=
  ⟨fun i x => av r (k.entry i) x,fun i x => positive (k.nonneg i) x r,
   k.av_row r,k.av_col r⟩

lemma Kernel.small (k : Kernel d) (r : ℕ) (i x : Site d) :
    (k.mean r).entry i x ≤ 1/vol d r :=
  div_le_div_of_nonneg_right (k.row i _) (vol_pos _ _).le

lemma schur (k : Kernel d) (Λ Q : Region d) (g : Site d → ℝ) :
    ∑ x ∈ Λ, (∑ y ∈ Q, k.entry x y * g y)^2 ≤ ∑ y ∈ Q, (g y)^2 := by
  have p (x) : (∑ y ∈ Q, k.entry x y * g y)^2 ≤ ∑ y ∈ Q, k.entry x y * (g y)^2 := by
    have h := sum_mul_sq_le_sq_mul_sq Q (fun y => √(k.entry x y))
      (fun y => √(k.entry x y) * g y)
    simp only [←mul_assoc,←sq,mul_pow,sq_sqrt (k.nonneg _ _)] at h
    exact h.trans (mul_le_of_le_one_left
      (sum_nonneg fun y _ => mul_nonneg (k.nonneg _ _) (sq_nonneg _)) (k.row x Q))
  apply (sum_le_sum (s:=Λ) fun i _ => p i).trans
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [←Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (k.column y Λ)

end Gibbs.SpatialGradient
