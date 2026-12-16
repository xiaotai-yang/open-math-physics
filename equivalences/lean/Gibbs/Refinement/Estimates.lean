import Gibbs.Refinement.Seed

/-! # Use one error envelope for space, preparation and the correction -/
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
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

variable {u v h : ℕ → ℝ → ℝ}

def combined (d : ℕ) (u v h : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) :=
  stepCost d x (sqrt (u s x)) + (2*(sqrt (u s x)+sqrt (v s x)) + h s x)

lemma cost_decay (d : ℕ) (k : DecayAt 16 u) :
    DecayAt 2 (fun s x => stepCost d x (sqrt (u s x))) := by
  have h : DecayAt (2*2) u := k.weaken (by norm_num)
  have a := h.root
  have p : DecayAt 2 (fun _ x => (size d*x)^2) := by
    have w := size_pos d
    exact ((DecayAt.power 2).scale (show 0 < size d^2 from pow_pos w _)).dominate
      (fun _ _ _ _ => le_of_eq (mul_pow _ _ _))
  have m := cost_pos d
  exact (a.scale (by norm_num : (0:ℝ)<4)).add
    ((p.add (p.add a)).scale (show 0 < 6*costAt d from mul_pos (by norm_num) m))

lemma total_decay (d : ℕ) (k : DecayAt 16 u) (l : DecayAt 4 v) (j : DecayAt 2 h) :
    DecayAt 2 (combined d u v h) := by
  have a : DecayAt (2*2) u := k.weaken (by norm_num)
  have b : DecayAt (2*2) v := l
  exact (cost_decay d k).add (((a.root.add b.root).scale zero_lt_two).add j)

lemma step_nonneg (d : ℕ) (δ : ℝ) (h : 0 ≤ η) : 0 ≤ stepCost d δ η := by
  exact add_nonneg (mul_nonneg (by norm_num) h)
    (mul_nonneg (mul_nonneg (by norm_num) (cost_pos d).le)
      (add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) h)))

lemma restrict {m : ℕ} (b : BoundaryAt F a s δ) (l : m ≤ a) : BoundaryAt F m s δ :=
  fun H v I i x y => b H v I i x fun _ g _ j => (y _ g _ j).mono (Nat.mul_le_mul_right _ l)

end Refinement
end Gibbs
