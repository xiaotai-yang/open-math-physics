import Gibbs.Rotation.Quadratic

/-! # Apply a local rotation in the correcting direction -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ ω : State μ} {P Q A B Y X U V : Op μ} {δ ε η : ℝ}

def act (U A : Op μ) := U*A*Uᴴ
def first (B A : Op μ) := B*A - A*B

structure Turn (B U : Op μ) (δ : ℝ) : Prop where
  unit : U ∈ unitary _
  skew : Bᴴ = -B
  coeff : ‖B‖ ≤ δ
  near : ‖U-1‖ ≤ δ
  approx : ‖U-1-B‖ ≤ δ^2

lemma make_turn (h : Bᴴ = -B) (k : ‖B‖ ≤ δ) : ∃ U, Turn B U δ := by
  obtain ⟨U,u,x,y⟩ := cayley h
  exact ⟨U,u,h,k,x.trans k,y.trans (pow_le_pow_left₀ (norm_nonneg _) k 2)⟩

omit [DecidableEq μ] in
lemma act_mul (U V A : Op μ) : act (U*V) A = act U (act V A) := by
  simp only [act,conjTranspose_mul,Matrix.mul_assoc]

lemma act_one (A : Op μ) : act 1 A = A := by rw [act,conjTranspose_one,one_mul,mul_one]

omit [DecidableEq μ] in
lemma act_sub (U A Y : Op μ) : act U (A-Y) = act U A - act U Y := by
  rw [act,Matrix.mul_sub,Matrix.sub_mul]; rfl

lemma act_norm (u : U ∈ unitary _) (A : Op μ) : ‖act U A‖ = ‖A‖ := by
  rw [act,CStarRing.norm_mul_mem_unitary _ (show Uᴴ ∈ unitary _ from Unitary.star_mem u),
    CStarRing.norm_mem_unitary_mul _ u]

lemma act_idle (u : U ∈ unitary _) (e : Commute U A) : act U A = A := by
  rw [act,e.eq,Matrix.mul_assoc,show U*Uᴴ = 1 from u.2,mul_one]

lemma first_norm (b : ‖B‖ ≤ δ) (A : Op μ) : ‖first B A‖ ≤ 2*δ*‖A‖ := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg A)]

lemma act_change (u : U ∈ unitary _) (b : ‖U-1‖ ≤ δ) (A : Op μ) :
    ‖act U A - A‖ ≤ 2*δ*‖A‖ := by
  have m : act U A - A = first (U-1) A * Uᴴ := by
    rw [act,first,Matrix.sub_mul U 1,one_mul,Matrix.mul_sub,mul_one,
      sub_sub_sub_cancel_right,Matrix.sub_mul,Matrix.mul_assoc A,
      show U*Uᴴ = 1 from u.2,mul_one]
  rw [m,CStarRing.norm_mul_mem_unitary _ (show Uᴴ ∈ unitary _ from Unitary.star_mem u)]
  exact first_norm b A

end Rotation
end Gibbs
