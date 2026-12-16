import Gibbs.Bicolor.Record

/-! # Choosing the mask activity independently of the defect activity -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

lemma paid_probe (p c : ℝ) (F : Region d → Op (Bits Λ)) (H : Op (Bits Λ)) :
    pay p (probe (pay c F) H) = pay (p*(c*c)) (probe F H) := by
  funext U
  rw [pay,probe,pay,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,smul_smul,← mul_pow,← mul_pow,pay,probe,mul_assoc]

lemma Spread.pay (f : Spread Λ k R F) (c : ℝ) : Spread Λ k R (pay c F) := by
  refine ⟨fun A i => (f.local_op A i).scale _,?_⟩
  intro A i B j m
  rw [Mask.pay,Mask.pay,Mask.pay,card_union_of_disjoint m.disjoint,pow_add,
    f.factors A i B j m,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

lemma disc_bound (c : ℝ) (h : 0 < c) (u : ‖F X‖ ≤ c^X.card) :
    ‖pay c⁻¹ F X‖ ≤ (1:ℝ)^X.card := by
  rw [pay,norm_smul,Real.norm_of_nonneg (by positivity),one_pow,inv_pow]
  exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using u)

lemma discount (a : Base Λ D k g) (u : Expansion Λ D W k p F) (v : HermitianOn Λ W)
    (l : k ≤ R) :
    let G := pay (price d k g)⁻¹ (columns (total Λ D) F)
    Spread Λ k R G ∧ G ∅ = 1 ∧ ∀ T ⊆ Λ, ‖G T‖ ≤ (1:ℝ)^T.card := by
  have z : Spread Λ k R (columns (total Λ D) F) :=
    ⟨fun _ i => local_columns a u i,col_factors u v l⟩
  refine ⟨z.pay _,?_,fun _ i => disc_bound _ (lt_of_lt_of_le zero_lt_one (price_ge d k a.nonneg))
    (col_bound a u v i)⟩
  rw [pay,card_empty,pow_zero,one_smul,col_one _ u.empty]


end Gibbs.Bicolor
