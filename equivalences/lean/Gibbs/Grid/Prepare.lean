import Gibbs.Grid.Circuit

/-! # From one boundary test to local preparation in bounded depth -/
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
namespace Grid
variable {d z M R r s a k : ℕ} {Λ I S Q T U P A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {p q : Site d} {ρ σ : State (Block H)}

def width (d : ℕ) := 4^d * 40
def mesh (d s : ℕ) := width d * (128*s)
def aspect (d : ℕ) := (6*width d + 18)*128+256

lemma width_pos (d : ℕ) : 0 < width d := by unfold width; positivity
lemma mesh_pos (h : 0 < s) (d : ℕ) : 0 < mesh d s := by
  unfold mesh width
  positivity

def Prepares (H : Sample d) (z M : ℕ) (ε : ℝ) :=
  ∃ f, Circuit H z (4^d) f ∧ ∀ ρ : State (Block H), LocalError H (f ρ) H.sites (M*z) ε

lemma LocalError.relax (h : LocalError H ρ X s δ) (p : δ ≤ ε) :
    LocalError H ρ X s ε := fun _ y k w => Within.relax (h y k w) p

theorem _root_.Gibbs.Bounds.prepare (b : Bounds F R J) (M : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ G ⊆ F, ∀ s : ℕ, 0 < s → R ≤ s →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → BoundaryAt G (aspect d) s δ →
      ∀ H ∈ G, Prepares H (mesh d s) M (C*(δ^4+exp (-c*s))) := by
  obtain ⟨K,c,p,q,u⟩ := b.fill (6*width d)
  refine ⟨(1+budget d (4^d) M)*K,c,by positivity,q,?_⟩
  intro G sub s h i δ g j v H w
  have e : 0 ≤ K*(δ^4+exp (-c*s)) := by positivity
  obtain ⟨f,t,m⟩ := Grid.prepare (u G sub s i δ g j v) w e (mesh_pos h d)
    (by unfold mesh width; rw [mul_assoc])
    (by unfold mesh; rw [mul_assoc])
  refine ⟨f,t,fun ρ => (m ρ M).relax ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) e

end Grid
end Gibbs
