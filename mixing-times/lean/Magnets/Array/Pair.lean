import Magnets.Array.Window

/-! # Second moments receive no contributions from other bonds -/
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

lemma mixed_right (p : Insertion c X P T₁ m) (r : Insertion c X P T₂ m)
    (t : e ∈ touch Q x) :
    A * (T₁ e * halfSum E T₂) * A = (1/2:ℂ) • (A * (T₁ e * T₂ e) * A) := by
  rw [halfSum,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.mul_sum,
    Matrix.sum_mul,sum_eq_single_of_mem e (q.inc t)]
  intro f m n
  exact sys.two p r q.vac q.self (touch_iff.mp t).1 (q.valid m) (q.home t) n.symm

lemma mixed_left (p : Insertion c X P T₁ m) (r : Insertion c X P T₂ m)
    (t : e ∈ touch Q x) :
    A * (halfSum E T₁ * T₂ e) * A = (1/2:ℂ) • (A * (T₁ e * T₂ e) * A) := by
  rw [halfSum,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.sum_mul,sum_eq_single_of_mem e (q.inc t)]
  intro f m n
  exact sys.two p r q.vac q.self (q.valid m) (touch_iff.mp t).1 (q.span _ m) n

lemma price_each (t : e ∈ touch Q x) :
    A * (V₁ e * halfSum E V₁) * A = -(A * price e * A) := by
  have k := (touch_iff.mp t).1
  rw [sys.mixed_right q sys.first sys.first t,under_eq (q.under (q.inc t))
    q.self (sys.pair_proj k).herm (sys.square _ k),price]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  module

lemma prices :
    A * (share Q V₂ x - share Q V₁ x * halfSum E V₁) * A = A * share Q price x * A := by
  rw [Matrix.mul_sub,Matrix.sub_mul,sys.first_zero q sys.second,zero_sub,share,share,halfSum.eq_def (touch Q x) V₁,
    halfSum.eq_def (touch Q x) price,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul,
    ←smul_neg,←sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun _ t => (congrArg Neg.neg (sys.price_each q t)).trans
    (neg_neg _))

end System
end ArrayModel
end Chiral
end Magnets
