import Magnets.Block.Cost

/-! # First-order dressing and a cubic effective Hamiltonian

Only a first-order estimate on the rotation of the vacuum is needed.
All constants here are independent of the dimension of the matrix algebra.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

namespace Dress

def series (H V W : Op μ) (δ : ℝ) := H + (δ:ℂ) • V + (δ:ℂ)^2 • W
def target (B C : Op μ) (δ : ℝ) := (δ:ℂ)^2 • B + (δ:ℂ)^3 • C
def residual (v : Gate μ) (H V W B C : Op μ) (δ : ℝ) :=
  turn v (series H V W δ) - H - target B C δ
def guess (P L : Op μ) (δ : ℝ) := P - (δ:ℂ) • (L*P)
def miss (v : Gate μ) (P L : Op μ) (δ : ℝ) := v.valᴴ*P - guess P L δ

structure Algebra (H V W P L B C : Op μ) : Prop where
  h : H.IsHermitian
  first : V.IsHermitian
  second : W.IsHermitian
  left : L.IsHermitian
  b : B.IsHermitian
  c : C.IsHermitian
  proj : Projection P
  zero : H*P = 0
  cancel : H*L*P = V*P
  two : P*(W-V*L)*P = P*B*P
  three : P*(L*V*L-W*L-L*W)*P = P*C*P

structure Size (v : Gate μ) (H V W P L B C : Op μ) (δ m : ℝ) : Prop where
  one : 1 ≤ m
  pos : 0 ≤ δ
  small : δ ≤ 1
  h : ‖H‖ ≤ m
  first : ‖V‖ ≤ m
  second : ‖W‖ ≤ m
  l : ‖L‖ ≤ m
  b : ‖B‖ ≤ m
  c : ‖C‖ ≤ m
  near : ‖v.val - 1‖ ≤ m*δ
  miss : ‖Dress.miss v P L δ‖ ≤ m*δ^2

lemma norm_scale (p : 0 ≤ δ) (A : Op μ) : ‖(δ:ℂ) • A‖ = δ*‖A‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]

lemma norm_power (p : 0 ≤ δ) (n : ℕ) (A : Op μ) : ‖(δ:ℂ)^n • A‖ = δ^n*‖A‖ := by
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]

lemma norm_chain {a b : ℝ} (x : ‖A‖ ≤ a) (y : ‖B‖ ≤ b) : ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul x y (norm_nonneg _) ((norm_nonneg _).trans x))

lemma trim (k : Projection P) (A : Op μ) : ‖A*P‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) k.bound)

lemma shave (k : Projection P) (A : Op μ) : ‖P*A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) k.bound)

lemma norm_turn_sub (v : Gate μ) (A : Op μ) :
    ‖turn v A - A‖ ≤ 2*‖v.val-1‖*‖A‖ := by
  have e : turn v A - A = v.val*(A*(v.val-1)ᴴ) + (v.val-1)*A := by
    rw [turn_eq,conjTranspose_sub,conjTranspose_one]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ v.property]
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by rw [l2_opNorm_conjTranspose];ring)

end Dress
end Chiral
end Magnets
