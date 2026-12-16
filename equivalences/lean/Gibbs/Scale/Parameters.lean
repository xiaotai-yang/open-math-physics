import Gibbs.Scale.Checks

/-! # One set of integer radii for the entire iteration -/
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
namespace Scale
variable {d R a k r s n M z : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

def speed (d : ℕ) := 4^d*(6*width d)
def testSize (d : ℕ) := speed d+2*width d+speed d
def need (d : ℕ) := (testSize d+18)*128+256
def zoom (d : ℕ) := (speed d+speed d+6)*128
def big (d M : ℕ) := speed d + M*zoom d + speed d + 6 + testSize d + 6

lemma zoom_two (d : ℕ) : 2 ≤ zoom d := by unfold zoom; omega

lemma restrict_test (v : BoundaryAt F (need d) s δ) : BoundaryAt F (aspect d) s δ := by
  have k : 6*width d ≤ speed d := Nat.le_mul_of_pos_left _ (by positivity)
  have h : aspect d ≤ need d := by unfold aspect need testSize;omega
  intro H y I i e m
  exact v H y I i e fun _ l _ f => (m _ l _ f).mono (Nat.mul_le_mul_right _ h)

lemma dist_eq (d s : ℕ) : Register.distance d s = speed d * (128*s) := by
  unfold Register.distance speed mesh
  ring

lemma zoom_eq (d s : ℕ) :
    zoom d*s = Register.distance d s+Register.distance d s+6*(128*s) := by
  rw [dist_eq,zoom]
  ring

lemma window_eq (d s : ℕ) :
    Register.distance d s + 2*mesh d s + Register.distance d s = testSize d*(128*s) := by
  rw [dist_eq,mesh,testSize]
  ring

lemma mesh_ge (d s : ℕ) : 128*s ≤ mesh d s :=
  Nat.le_mul_of_pos_left _ (width_pos _)

lemma room (d M s : ℕ) :
    6*(128*s)+testSize d*(128*s)+6*(128*s) ≤ big d M * mesh d s := by
  apply le_trans _ (Nat.mul_le_mul_left _ (mesh_ge d s))
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold big;omega)

lemma enlargement (d M s : ℕ) :
    Register.distance d s + M*(zoom d*s) + Register.distance d s ≤ big d M * mesh d s := by
  rw [dist_eq]
  have h : M*(zoom d*s) ≤ M*zoom d*(128*s) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_trans _ (Nat.mul_le_mul_left _ (mesh_ge d s))
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold big;omega)

lemma big_enough (p : Small I (M*(zoom d*s))) :
    Small I (big d M*mesh d s) ∧
    Small (hood Λ I (Register.distance d s)) (big d M*mesh d s) := by
  have m := enlargement d M s
  exact ⟨fun _ i _ j => (p _ i _ j).mono (by omega),
    fun _ i _ j => (small_hood p Λ (Register.distance d s) _ i _ j).mono m⟩

end Scale
end Gibbs
