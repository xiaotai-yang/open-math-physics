import Gibbs.Bicolor.Twist

/-! # Locality and norm of the conditional amplitudes -/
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

def columns (H : Op (Bits Λ)) (F : Region d → Op (Bits Λ)) (X : Region d) :=
  amplitude H (F X)
def price (d k : ℕ) (g : ℝ) := Real.exp (2 * (g * ((2*k+1)^d : ℕ))) * 2

lemma price_ge (d k : ℕ) (j : 0 ≤ g) : 1 ≤ price d k g := by
  apply one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (by norm_num)

lemma local_columns (a : Base Λ D k g) (u : Expansion Λ D W k p F) (x : X ⊆ Λ) :
    Supported (hood Λ X k) (columns (total Λ D) F X) := by
  have h := root_local (u.local_op X x)
  rw [columns,amplitude,a.drop x h (Subset.refl _),move]
  have y := core_local Λ D (hood Λ X k)
  exact ((unit_local y _).mul (h.weaken (sub_hood x))).mul (unit_local y _)

lemma root_bound (v : 0 ≤ H) (b : ‖H‖ ≤ (2:ℝ)^k) : ‖Mask.root H‖ ≤ (2:ℝ)^k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [root_norm v,sq]
  exact b.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

lemma col_bound (a : Base Λ D k g) (u : Expansion Λ D W k p F) (v : HermitianOn Λ W)
    (x : X ⊆ Λ) : ‖columns (total Λ D) F X‖ ≤ price d k g ^ X.card := by
  have h := root_local (u.local_op X x)
  have j : ‖core Λ D (hood Λ X k)‖ ≤ g * ((2*k+1)^d : ℕ) * X.card := by
    rw [mul_assoc,mul_comm _ (X.card:ℝ)]
    apply le_trans (a.core_cost hood_sub)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hood_card Λ X k) a.nonneg
  rw [columns,amplitude,a.drop x h (Subset.refl _)]
  apply le_trans (move_cost (by norm_num) j _)
  rw [price,mul_pow,← Real.exp_nat_mul,mul_comm (X.card:ℝ),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (root_bound (u.pos v X x) (u.bound _ x)) (Real.exp_pos _).le

lemma col_one (H : Op (Bits Λ)) (e : F ∅ = 1) : columns H F ∅ = 1 := by
  rw [columns,e,amplitude,Mask.root_one,move,Matrix.mul_one,opposite]

lemma move_product (H : Op (Bits Λ)) (t : ℝ) (A B : Op (Bits Λ)) :
    move H t (A*B) = move H t A * move H t B := by
  rw [move,move,move]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (time (-t) H) (time t H),cancel,Matrix.one_mul]

lemma col_factors (u : Expansion Λ D W k p F) (v : HermitianOn Λ W) (l : k ≤ R) :
    Factors (space d R) Λ (columns (total Λ D) F) := by
  intro X x Y y j
  have c : Remote (space d k) X Y := fun _ i _ z m => j _ i _ z (Near.mono m l)
  have h := (u.local_op _ x).apart (u.local_op _ y) x y j.disjoint
  rw [columns,columns,columns,u.factors _ x _ y c,amplitude,amplitude,amplitude,
    root_prod (u.pos v _ x) (u.pos v _ y) h,move_product]


end Gibbs.Bicolor
