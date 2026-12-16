import Gibbs.Rotation.Broad
import Gibbs.Stretched.Equivalence

/-! # Consistent radii at every stage of the preparation -/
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

/-- Current propagation radius and half the spacing between gate centers. -/
def reach (d s : ℕ) := zoom d * s
def pitch (d s : ℕ) := 8 * reach d s

def shape (d : ℕ) := 8 * zoom d + 12
def test (d : ℕ) := 100 * zoom d * zoom d
def input (d : ℕ) := (test d+18)*128+256 + need d
def initial (d : ℕ) := 100*zoom d

lemma growth (d : ℕ) : 128 ≤ zoom d ∧ 1+48*4^d ≤ zoom d := by
  have p : 4^d ≤ speed d := Nat.le_mul_of_pos_right _ (by
    have := width_pos d
    positivity)
  unfold zoom
  omega

lemma pitch_pos (d : ℕ) (x : 0 < s) : 0 < pitch d s := by
  have := zoom_pos d
  unfold pitch reach
  positivity

lemma margin (d s : ℕ) : 128*s ≤ reach d s := Nat.mul_le_mul_right _ (growth d).1

lemma growth_space (d s : ℕ) :
    reach d s + 4^d*(6*pitch d s) ≤ reach d (zoom d*s) := by
  change reach d s + 4^d*(6*(8*reach d s)) ≤ zoom d * reach d s
  apply le_trans _ (Nat.mul_le_mul_right _ (growth d).2)
  exact le_of_eq (by ring)

lemma separation (d s : ℕ) :
    reach d s+6*(128*s)+reach d s ≤ pitch d s ∧ 4*reach d s ≤ pitch d s := by
  have := margin d s
  unfold pitch
  omega

lemma nested (d s : ℕ) : reach d s ≤ reach d (zoom d*s) :=
  Nat.le_mul_of_pos_left _ (zoom_pos d)

lemma relative (d s : ℕ) :
    test d*(128*s) = 12800 * reach d (zoom d*s) := by unfold reach test;ring

lemma test_bounds (d s : ℕ) :
    reach d s+6*pitch d s+reach d s ≤ (test d+6)*(128*s) ∧
    reach d (zoom d*s)+2*pitch d (zoom d*s)+reach d (zoom d*s) ≤
      (test d+6)*(128*s) := by
  rw [add_mul,relative]
  unfold pitch
  have := nested d s
  omega

lemma biggest (d s : ℕ) :
    let k := reach d (zoom d*s)
    k+(6*(128*s)+(k+2*pitch d (zoom d*s)+k)+6*(128*s))+k ≤ shape d*pitch d s := by
  dsimp only
  have a : shape d * pitch d s = 64*reach d (zoom d*s) + 96*reach d s := by
    unfold shape pitch reach
    ring
  rw [a]
  unfold pitch
  have := margin d s
  omega

end Refinement
end Gibbs
