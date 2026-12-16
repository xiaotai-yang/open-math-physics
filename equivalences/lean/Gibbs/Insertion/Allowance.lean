import Gibbs.Insertion.Initial

/-! # Accounting for a buffer around a disconnected support -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



def loss (d R n : ℕ) (ε : ℝ) :=
  2*(2^d/(n:ℝ)^2)+8*multiplier d R*ε*vol d (n^4)

lemma allowance (i : X ⊆ Λ) (g : 1 ≤ n) (m : 0 ≤ ε) (r : 0 ≤ b) (q : b ≤ 2)
    (w : u ≤ 1) (R : ℕ) :
    b*size Λ (hood Λ X (n^2)) (n^4)+8*multiplier d R*(ε*X.card)*u ≤
      (b+loss d R n ε)*size Λ X (n^4) := by
  have c := multiplier_pos d R
  have y := size_pos Λ X (n^4)
  have h := mul_le_mul_of_nonneg_left (enlarge Λ X g) r
  have o := mul_le_mul_of_nonneg_right q
    (show 0 ≤ 2^d/(n:ℝ)^2*size Λ X (n^4) by positivity)
  have j := mul_le_mul_of_nonneg_left (card_cost i (n^4))
    (show 0 ≤ 8*multiplier d R*ε by positivity)
  have a := mul_le_of_le_one_right (show 0 ≤ 8*multiplier d R*(ε*X.card) by positivity) w
  unfold loss
  linarith

lemma Bound.move (o : Bound F (n^4) K b) (m : 0 ≤ K) (p : 0 ≤ b) (q : b ≤ 2)
    (i : X ⊆ Λ) (w : 1 ≤ n) (k : Supported (hood Λ X (n^2)) G.mat)
    (v : Split X H G R J ε) (g : Short d R J ρ)
    (t : |x| ≤ 1) (e : 0 ≤ u) (y : u ≤ ρ) (h : Supported X A) :
    ‖F (run H (vertical x*u) A)‖ ≤ K*exp ((b+loss d R n ε)*size Λ X (n^4))*‖A‖ := by
  have a := o.initial m p q (sub_hood i) hood_sub k H x u J ε R
  apply (v.propagate g t e y (by positivity) a h).trans
  rw [mul_assoc K (exp (b*size Λ (hood Λ X (n^2)) (n^4))),←exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (allowance i w v.nonneg.2 p q (y.trans (g.small.trans (by norm_num))) R)) m)
    (norm_nonneg _)

end Gibbs.Insertion

