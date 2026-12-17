import Magnets.Ward.Double
import Magnets.Ward.Two

/-!
# Packets forming one spatial scale

The column of their Gram matrix has the gradient of the imaginary
macroscopic profile to first order. The diagonal need not be constant.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def loss (n t s : ℕ) := t * invs n + s * invs t
def tolerance (K : ℝ) (n t s : ℕ) := K * invs n * loss n t s

lemma loss_pos (p : 0 < n) (q : 0 < t) (s : ℕ) : 0 < loss n t s := by
  have := invs_pos p
  have := invs_pos q
  unfold loss
  positivity

lemma tolerance_pos (i : 1 ≤ K) (p : 0 < n) (q : 0 < t) (s : ℕ) :
    0 < tolerance K n t s := mul_pos (mul_pos (by positivity) (invs_pos p)) (loss_pos p q s)

def column {ι : Type} (I : Finset ι) (w : ℝ) (F : ι → Profile) (x : Site 2) : Profile :=
  ∑ i ∈ I, ((w:ℂ)*conj (F i x)) • F i

structure Band (h : Profile) (n t : ℕ) (K : ℝ) where
  index : Type
  all : Finset index
  center : index → Site 2
  field : index → Profile
  weight : ℝ
  positive : 0 < t
  fits : t ≤ n
  nonneg : 0 ≤ weight
  packet : ∀ i ∈ all, Packet (center i) t K (field i)
  mass : all.card * weight ≤ K*n*invs t
  overlap : ∀ x : Site 2,
    ∑ i ∈ all, (if center i ∈ ball x (4*t) then weight else 0) ≤ K*t*invs n
  approx : ∀ (x : Site 2) (s : ℕ), CloseOn (ball x s) (tolerance K n t s)
    (column all weight field x + Complex.I • h)

variable (W : Band h n t K)

def Band.combine (X : Stream Λ) (a b : Axis) :=
  ∑ i ∈ W.all, (W.weight:ℂ) • Z X a b (W.field i)

def Band.applyTo (X : Stream Λ) (a b : Axis) (A : Op (Bits Λ)) :=
  ∑ i ∈ W.all, (W.weight:ℂ) • L X a b (W.field i) A

def Band.valid (X : Stream Λ) (m : Test (Bits Λ)) (δ M : ℝ) :=
  ∀ i ∈ W.all, Pairing X m δ M (W.field i)

def Band.col (x : Site 2) : Profile := column W.all W.weight W.field x

include W in
lemma Band.large : 0 < n := W.positive.trans_le W.fits

include W in
lemma Band.tol (i : 1 ≤ K) (s : ℕ) : 0 < tolerance K n t s :=
  tolerance_pos i W.large W.positive s

lemma Band.weighted {F : W.index → Op (Bits Λ)} (i : 0 ≤ u)
    (q : ∀ l ∈ W.all, ‖F l‖ ≤ u) :
    ‖∑ l ∈ W.all, (W.weight:ℂ) • F l‖ ≤ K*n*invs t*u := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => W.weight*u) ?_).trans ?_)
  · intro l m
    rw [norm_smul,Complex.norm_real,norm_of_nonneg W.nonneg]
    exact mul_le_mul_of_nonneg_left (q l m) W.nonneg
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right W.mass i

lemma Band.local_sum (p : 0 ≤ u) (F : W.index → Op (Bits Λ)) (x : Site 2)
    (out : ∀ l ∈ W.all, W.center l ∉ ball x (4*t) → F l = 0)
    (inside : ∀ l ∈ W.all, ‖F l‖ ≤ u) :
    ‖∑ l ∈ W.all, (W.weight:ℂ) • F l‖ ≤ K*t*invs n*u := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (W.overlap x) p))
  rw [Finset.sum_mul]
  refine sum_le_sum fun l m => ?_
  rw [norm_smul,Complex.norm_real,norm_of_nonneg W.nonneg]
  split
  · exact mul_le_mul_of_nonneg_left (inside l m) W.nonneg
  next n => rw [out _ m n,norm_zero,mul_zero,zero_mul]

end Magnets.Ward
