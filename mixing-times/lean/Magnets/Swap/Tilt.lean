import Magnets.Swap.Scalar

/-! # Exponential moments of the patch swap -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

def scaled (l : S ⊆ Λ) (t : ℝ) := (t:ℂ) • swapOp l

lemma scaled_herm (l : S ⊆ Λ) (t : ℝ) : (scaled l t).IsHermitian :=
  (swap_herm l).smul (Complex.conj_ofReal _)

lemma tilt_local (g : Signs s) (p : 0 < δ) (l : S ⊆ Λ) (m : S.card ≤ n)
    (e : |t| ≤ 1) (u : 2*|t| ≤ width δ n) :
    Cone (Two s δ S) (NormedSpace.exp (scaled l t)) := by
  have q := allow_swap g p l m _ ((tilt_amplitude e).trans u)
  have h := q.scale (cosh_pos t).le
  rw [smul_add,smul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ (cosh_pos t).ne'] at h
  rw [scaled,exp_involution (swap_square l)]
  exact h

lemma tilt_moment (l : S ⊆ Λ) (e : |t| ≤ 1) (ρ σ : State (Bits Λ)) :
    ((ρ.prod σ).mean (NormedSpace.exp (scaled l t))).re ≤ exp (t*test ρ σ l + 2*t^2) := by
  rw [scaled,exp_involution (swap_square l),State.mean_add,State.mean_smul,State.mean_smul,
    State.mean_one,mul_one,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  apply tilt_estimate e
  exact (Complex.abs_re_le_norm _).trans (((ρ.prod σ).mean_bound _).trans_eq (swap_norm l))

end Magnets.Lee.Flow
