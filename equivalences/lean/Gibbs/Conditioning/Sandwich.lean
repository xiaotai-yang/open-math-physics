import Gibbs.Conditioning.LogIdentity

/-!
# Matrix form of the logarithm identity with an exterior effect

The original dynamics appears *inside* the commutator. The perturbed
dynamics only acts by isometries on the resulting small operator.
-/
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Energy
open CKG
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Energy ι)

def cross := X.power (-(1/2)) * Y.power (1/2)

def Sandwich (B : Op ι) :=
  Y.power (1/2) * B * Y.power (1/2) = X.power 1

variable {X Y} {B : Op ι}

lemma Sandwich.left (p : X.Sandwich Y B) : X.cross Y * B = X.power (1/2) * Y.power (-(1/2)) := by
  have e : Y.power (1/2) * B = X.power 1 * Y.power (-(1/2)) := by
    rw [← show _ = X.power 1 from p, Matrix.mul_assoc _ (Y.power (1/2)) _,
      power_mul,add_neg_cancel,power_zero,mul_one]
  rw [cross,Matrix.mul_assoc,e,← Matrix.mul_assoc,power_mul,
    show -(1/2:ℝ)+1 = 1/2 by norm_num]


lemma Sandwich.right (p : X.Sandwich Y B) :
    B * (X.cross Y)ᴴ = Y.power (-(1/2)) * X.power (1/2) := by
  have e : B * Y.power (1/2) = Y.power (-(1/2)) * X.power 1 := by
    rw [← show _ = X.power 1 from p, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      power_mul,neg_add_cancel,power_zero,one_mul]
  rw [cross,conjTranspose_mul,power_star,power_star,← Matrix.mul_assoc,e,Matrix.mul_assoc,
    power_mul,show (1:ℝ)+ -(1/2) = 1/2 by norm_num]

lemma Sandwich.unit (p : X.Sandwich Y B) : X.cross Y * B * (X.cross Y)ᴴ = 1 := by
  rw [p.left,cross,conjTranspose_mul,power_star,power_star,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (Y.power (-(1/2))) _,power_mul,
    neg_add_cancel,power_zero,mul_one,power_mul,add_neg_cancel,power_zero]

lemma Sandwich.piece (p : X.Sandwich Y B) (k : ι × ι) (F : Op ι) :
    X.cross Y * (B * Y.piece k F - Y.piece k F * B) * (X.cross Y)ᴴ =
      X.shift (Y.freq k) (Y.piece k F) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc _ B,p.left,
    ← Matrix.mul_assoc (X.cross Y) (Y.piece k F),Matrix.mul_assoc _ B,p.right,
    cross,conjTranspose_mul,power_star,power_star]
  have e (s : ℝ) :
      X.power s * Y.power (-s) * Y.piece k F * (Y.power s * X.power (-s)) =
        (exp (s * -Y.freq k) : ℂ) • X.slide s (Y.piece k F) := by
    have v := Y.power_piece k F (-s)
    rw [neg_neg,neg_mul,← mul_neg] at v
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (X.power s * _) _ (Y.power s),
      Matrix.mul_assoc (X.power s),← Matrix.mul_assoc (Y.power (-s)),v,
      Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have a := e (1/2)
  have b := e (-(1/2))
  rw [neg_neg] at b
  rw [a,b,shift,show (1/2:ℝ) * -Y.freq k = -Y.freq k/2 by ring,
    show -(1/2:ℝ) * -Y.freq k = Y.freq k/2 by ring]

variable (X Y B)
def transported (F : Op ι) (x : ℝ) :=
  let W := Y.rotate (-(logistic x)) F
  X.rotate (logistic x) (X.cross Y * (B * W - W * B) * (X.cross Y)ᴴ)

lemma transported_sum {α : Type*} [Fintype α] (F : α → Op ι) (x : ℝ) :
    X.transported Y B (∑ i, F i) x = ∑ i, X.transported Y B (F i) x := by
  simp only [transported,rotate_sum,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]

variable {X Y B}
theorem Sandwich.integral (p : X.Sandwich Y B) (F : Op ι) :
    Integrable (X.transported Y B F) onUnit ∧
    (∫ x, X.transported Y B F x ∂onUnit) = (X.mat - Y.mat)*F - F*(X.mat - Y.mat) := by
  have part (k : ι × ι) : Integrable (X.transported Y B (Y.piece k F)) onUnit ∧
      (∫ x, X.transported Y B (Y.piece k F) x ∂onUnit) =
        (X.mat - Y.mat) * Y.piece k F - Y.piece k F * (X.mat - Y.mat) := by
    have eq : X.transported Y B (Y.piece k F) = fun x =>
        phase (Y.freq k) (-(logistic x)) •
          X.rotate (logistic x) (X.shift (Y.freq k) (Y.piece k F)) := by
      funext x
      simp only [transported,rotate_piece,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
        p.piece,rotate_scalar]
    rw [eq]
    obtain ⟨a,b⟩ := X.shift_integral (Y.freq k) (Y.piece k F)
    refine ⟨a, b.trans ?_⟩
    rw [← bracket_piece,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have eq : X.transported Y B F = fun x => ∑ k, X.transported Y B (Y.piece k F) x := by
    funext x
    rw [← transported_sum, pieces]
  rw [eq, integral_finset_sum _ fun k _ => (part k).1]
  refine ⟨integrable_finset_sum _ fun k _ => (part k).1, ?_⟩
  simp only [fun k => (part k).2,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,pieces]

end Gibbs.Energy
