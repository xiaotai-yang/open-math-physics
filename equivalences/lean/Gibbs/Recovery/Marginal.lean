import Gibbs.Recovery.Blocks

/-!
# Absorbing the inverse square root of a marginal

The inverse disappears after taking the state inner product. This step
does not estimate its norm.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {ρ : State μ} {σ : State κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {L : Energy κ}

structure Reduction (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ)
    (σ : State κ) (L : Energy κ) : Prop where
  mean : ∀ Y, ρ.mean (f Y) = σ.mean Y
  log : L.power 1 = σ.mat

def prepare (L : Energy κ) (Z : Col κ α) : Col κ α :=
  fun i => L.power (1/2) * (Z i)ᴴ

def normalize (f : Op κ →⋆ₐ[ℂ] Op μ) (L : Energy κ) (N : Col κ α) : Col μ α :=
  fun i => f ((N i)ᴴ * L.power (-(1/2)))

namespace Reduction

variable (p : Reduction ρ f σ L)
include p

lemma prep (Z : Col κ α) :
    trace (∑ i, (prepare L Z i)ᴴ * prepare L Z i) = pair σ Z Z := by
  rw [trace_sum, pair_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [prepare,conjTranspose_mul,conjTranspose_conjTranspose, Energy.power_star]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (L.power _) (L.power _), Energy.power_mul,
    show (1/2:ℝ) + 1/2 = 1 by norm_num,p.log,trace_mul_comm,Matrix.mul_assoc]
  rfl

lemma normalized (N : Col κ α) :
    pair ρ (normalize f L N) (normalize f L N) = trace (∑ i, (N i)ᴴ * N i) := by
  rw [trace_sum,pair_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [normalize, ← embed_star, ← map_mul,p.mean,conjTranspose_mul,Energy.power_star,
    conjTranspose_conjTranspose]
  rw [State.mean, ← p.log]
  simp only [← Matrix.mul_assoc]
  rw [Energy.power_mul, show (1:ℝ) + -(1/2) = 1/2 by norm_num, trace_mul_comm]
  simp only [← Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,Energy.power_zero,one_mul]
  exact trace_mul_comm _ _

lemma column_bound [DecidableEq α] {V : Op (κ × α)} (h : ‖V‖ ≤ 1) {Z : Col κ α}
    (k : SmallCol Z) :
    let W := normalize f L (blocks V (prepare L Z))
    (pair ρ W W).re ≤ 1 := by
  have e := blocks_bound h (prepare L Z)
  rw [p.prep] at e
  dsimp only
  rw [p.normalized]
  exact e.trans (small_pair σ k)

end Reduction
end Recovery
end Gibbs
