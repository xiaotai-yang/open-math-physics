import Magnets.Array.Pair

/-! # The cubic coefficient survives exactly in any finite square -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

variable {T₁ T₂ T₃ : Edge d → Op (Bits Λ)}
namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)

variable (q : Window Q x E I P A)
include sys q


lemma diagonal {f₀ : Edge d} (t : e ∈ touch Q x) (k : f₀ ∈ E) :
    A * (V₁ f₀ * V₁ e * halfSum E V₁) * A =
    if f₀=e then (1/2:ℂ) • (A * (V₁ e * V₁ e * V₁ e) * A) else 0 := by
  rw [halfSum,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.mul_sum,
    Matrix.sum_mul]
  split
  · subst f₀
    rw [sum_eq_single_of_mem e (q.inc t)]
    intro i j n
    exact sys.three q.vac q.self (q.valid k) (q.valid k) (q.valid j) (q.home t)
      (q.home t) (q.span _ j) (fun h => n h.2.symm)
  rename_i r
  rw [sum_eq_zero,smul_zero]
  exact fun _ j => sys.three q.vac q.self (q.valid k) (touch_iff.mp t).1 (q.valid j)
    (q.span _ k) (q.home t) (q.span _ j) (fun h => r h.1)

lemma triple (t : e ∈ touch Q x) :
    A * (halfSum E V₁ * V₁ e * halfSum E V₁) * A =
      (1/4:ℂ) • (A * (V₁ e * V₁ e * V₁ e) * A) := by
  conv => lhs;arg 1;arg 2;arg 1;arg 1;rw [halfSum]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_mul,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul]
  have r := sum_congr (Subset.antisymm (Subset.refl E) (Subset.refl E))
    (fun _ j => sys.diagonal q t j)
  rw [r,sum_ite_eq' _ e,if_pos (q.inc t)]
  module

lemma cubic_each (t : e ∈ touch Q x) :
    A * (halfSum E V₁ * V₁ e * halfSum E V₁) * A -
    A * (V₂ e * halfSum E V₁) * A - A * (halfSum E V₁ * V₂ e) * A = A * C₀ e * A := by
  have k := (touch_iff.mp t).1
  rw [sys.triple q t,sys.mixed_right q sys.second sys.first t,
    sys.mixed_left q sys.first sys.second t,←under_eq (q.under (q.inc t)) q.self
      (sys.pair_proj k).herm (sys.cubic _ k)]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  module

lemma splitting :
    A * (halfSum E V₁ * share Q V₁ x * halfSum E V₁ -
      share Q V₂ x * halfSum E V₁ - halfSum E V₁ * share Q V₂ x) * A =
      A * share Q C₀ x * A := by
  simp only [share,halfSum.eq_def (touch Q x),Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_sum,
    ←smul_sub,←sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun _ t => sys.cubic_each q t)

end System
end ArrayModel
end Chiral
end Magnets
