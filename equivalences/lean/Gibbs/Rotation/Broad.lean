import Gibbs.Rotation.Next

/-! # Passing from a small-region probability to a bounded number of boxes -/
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
open Contraction
variable {d z M n k r s t a : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

def mass (d M : ℕ) : ℝ := ((2*(M+12+2)+1)^d : ℕ)

lemma mass_pos (d M : ℕ) : 0 < mass d M := by unfold mass; positivity

lemma mass_ge (d M : ℕ) : 1 ≤ mass d M :=
  Nat.one_le_cast.mpr (Nat.one_le_of_lt (by positivity))

theorem Sparse.grow {v : Vacuum D} {ρ : State (D.V Λ)} (x : 0 < z)
    (q : Sparse v ρ (2*z) δ) (M : ℕ) : Sparse v ρ ((M+12)*z) (mass d M * δ) := by
  intro I i k
  rw [wt_loss _ _ i]
  have h := cover_loss (ω := ρ) (v := v) (δ := δ^2) x
    (I.image (index z)) i (fun x j => mem_image_of_mem _ j)
    (fun _ j t => q.at_region (j.trans i) t)
  refine h.trans ?_
  rw [mul_pow]
  have p : ((I.image (index z)).card : ℝ) ≤ mass d M := Nat.cast_le.mpr (index_count x k)
  exact mul_le_mul_of_nonneg_right (p.trans (by nlinarith [mass_ge d M])) (sq_nonneg _)

def tolerance (d M : ℕ) : ℝ := 1 / (2*(1+4*count d M)*mass d M)

lemma tol_pos (d M : ℕ) : 0 < tolerance d M := by
  unfold tolerance
  have := mass_pos d M
  positivity

lemma toll (k : 0 ≤ δ) (h : δ ≤ tolerance d M) :
    (mass d M*δ)^2 + 4 * count d M * (mass d M*δ) ≤ 1/2 := by
  have u := mass_pos d M
  have m : 0 ≤ mass d M*δ := by positivity
  have t := (le_div_iff₀ (by positivity : 0 < 2*(1+4*count d M)*mass d M)).mp h
  have g := mul_nonneg (Nat.cast_nonneg (α := ℝ) (count d M)) m
  have a : mass d M*δ ≤ 1 := by linarith
  nlinarith only [t,mul_le_of_le_one_right m a]

end Rotation
end Gibbs
