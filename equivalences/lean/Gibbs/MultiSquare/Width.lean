import Gibbs.MultiSquare.Bound
import Gibbs.Crossing.Sparse

/-! # A buffer with a positive fraction of the available radius -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Polynomial
namespace Gibbs.MultiSquare
open CkgGap Rotation Deflection LocalAverage SpatialGradient Response
open Threshold Detector Watch LevelExclusion
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y Z P : Op μ} {ρ : State μ}
  {R r s n ℓ w m j k l K : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η W D N ζ β : ℝ} {x y z : Site 2} {U V : Op H.Space}
  {f : Site 2 → Op H.Space} {σ : State H.Space} {p g : ℝ[X]}
variable {κ : Kernel 2}
variable {B : Plan F} {P₀ A₀ A₁ P₁ : ℝ} {G : Region 2}
variable {t₀ r₀ d₀ : ℕ}
open Separation
variable {α : ℕ}

def layers (R : ℕ) := 8*(R+1:ℝ)

lemma width (R s : ℕ) : ∀ᶠ r : ℕ in atTop,
    ∃ n : ℕ, 0 < n ∧ r/2+(s+n*R) ≤ r ∧ (r:ℝ) ≤ layers R*n := by
  let t := 4*(R+1)
  have p : 0 < t := by unfold t;omega
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (4*s)] with r j k
  let n := r/t
  have q : 1 ≤ n := (Nat.le_div_iff_mul_le p).mpr (by simpa)
  have e : n*t ≤ r := (Nat.le_div_iff_mul_le p).mp le_rfl
  have a : r < (n+1)*t := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  refine ⟨n,q,?_,?_⟩
  · have z : 4*(n*R) ≤ n*t := by
      unfold t
      rw [mul_left_comm,←mul_assoc]
      nlinarith
    omega
  have b : r ≤ 8*(R+1)*n := by
    apply a.le.trans
    apply (Nat.mul_le_mul_right t (by omega : n+1 ≤ 2*n)).trans_eq
    unfold t
    ring
  unfold layers
  exact_mod_cast b

lemma clipped (h : Small I (α*r)) (n : I.Nonempty) (i : I ⊆ Λ) (v : 0 < r) :
    ((hood Λ I r).card:ℝ) ≤ area α * (r:ℝ)^2 := by
  apply (Crossing.clip h n i v).trans_eq
  unfold area vol
  push_cast
  ring

lemma budget {N : ℝ} (w : 0 ≤ J) (i : 0 < n) (x : (r:ℝ) ≤ layers R*n)
    (p : N ≤ area α*(r:ℝ)^2) :
    4*(J*(N/n)) ≤ (4*(J*(area α*layers R))+1)*r := by
  have t := area_pos α
  have l : N/n ≤ area α*layers R*r := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    apply p.trans
    exact (mul_le_mul_of_nonneg_left (show (r:ℝ)^2 ≤ layers R*n*r by
      rw [sq]; exact mul_le_mul_of_nonneg_right x (by positivity)) t.le).trans_eq (by ring)
  have e := mul_le_mul_of_nonneg_left l w
  linarith [Nat.cast_nonneg (α:=ℝ) r]

end Gibbs.MultiSquare
