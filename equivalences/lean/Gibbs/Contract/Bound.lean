import Gibbs.Contract.Propagation

/-! # One norm multiplier for all volumes and all centers -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}
variable {U V L M : Op (D.V Λ)} {f : Op (D.V Λ) → Op (D.V Λ)}


def Good (d p : ℕ) (C c b : ℝ) :=
  ∀ {D : Layout d} {Λ : Region d} {f : Op (D.V Λ) → Op (D.V Λ)},
    Spreads D f C c → ∀ {x : Site d} {a : ℝ} {U : Op (D.V Λ)},
      Tiny D x p a U → Tiny D x p (a*b) (f U)

theorem constant (d p : ℕ) (q : 0 < C) (h : 0 < c) :
    ∃ b > 0, Good d p C c b := by
  obtain ⟨N,y,g⟩ := choose_cost d p q h
  refine ⟨((2*N:ℕ):ℝ)^p+3*3^p,by positivity,?_⟩
  intro D Λ f v x a U t
  have a₀ := Moment.nonneg t
  apply tiny (show 1 ≤ 2*N by omega)
  · exact mul_le_mul ((v.norm _).trans t.1) (le_add_of_nonneg_right (by positivity))
      (by positivity) a₀
  intro n i
  have z : N ≤ n/2 := by omega
  obtain ⟨Y,l,k⟩ := approx v t (y.trans z) (g _ z) (show n/2+n/2 ≤ n by omega)
  have o : (n:ℝ) ≤ ((n/2:ℕ):ℝ)*3 := by exact_mod_cast (show n ≤ n/2*3 by omega)
  refine ⟨Y,l,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) o p)
    (norm_nonneg _)).trans
  rw [mul_pow,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ (3:ℝ)^p)).trans
  rw [mul_comm 3 a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) a₀

end Gibbs.Contract
