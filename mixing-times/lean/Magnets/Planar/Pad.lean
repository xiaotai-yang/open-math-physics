import Magnets.Planar.Gates
import Magnets.ReachOut.Failure

/-! # Symmetric finite frames for testing escape through a side -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

variable {c : Port} {σ : Pt → Bool} {f : Marks}

open Percolation.ReachOut
variable {M : ℕ} {ε δ : ℝ}

def pad (o : Pt) (n r : ℕ) := cube (fun i => o i-r) (n+2*r)

lemma mem_pad : x ∈ pad o n r ↔ ∀ i, o i-r ≤ x i ∧ x i ≤ o i+n+r := by
  rw [pad,mem_cube]
  exact forall_congr' fun i => by omega

lemma pad_base (o : Pt) (n r : ℕ) : cube o n ⊆ pad o n r :=
  fun _ m => mem_pad.mpr fun i => by have := mem_cube.mp m i;omega

lemma pad_ball (m : x ∈ cube o n) (r : ℕ) : ball x r ⊆ pad o n r :=
  fun _ a => mem_pad.mpr fun i => by have := mem_cube.mp m i; have := mem_ball.mp a i;omega

lemma near_pad (m : x ∈ cube o n) (v : y ∈ pad o n r) : Near (n+r) x y :=
  fun i => by have := mem_cube.mp m i; have := mem_pad.mp v i;omega

def centers (o : Pt) (r i : ℕ) := pos o (i*(2*(r+1)+1):ℕ) 0

lemma placed (j : M*(2*(r+1)+1) ≤ n) (g : k ∈ range M) (o : Pt) :
    centers o r k ∈ cube o n := by
  have u := (Nat.mul_le_mul_right (2*(r+1)+1) (mem_range.mp g).le).trans j
  rw [centers,xy_cube,pos₀,pos₁]
  omega

lemma spaced (o : Pt) (r : ℕ) (h : n ≠ m) :
    Disjoint (ball (centers o r n) (r+1)) (ball (centers o r m) (r+1)) := by
  refine disjoint_left.mpr fun x a b => ?_
  have i := mem_ball.mp a 0
  have j := mem_ball.mp b 0
  simp only [centers,pos₀] at i j
  rcases lt_or_gt_of_ne h with t|t <;>
    have k := Nat.mul_le_mul_right (2*(r+1)+1) t <;> rw [Nat.succ_mul] at k <;> omega

def sampleBox (o : Pt) (n r : ℕ) := pad o n (n+r+1)

theorem many (j : percolates 2 half) (e : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r ≥ N, ∀ o : Pt,
    chance half (axial (sampleBox o n r)) (fun F => ¬ escapes (cube o n) (pad o n r) F) ≤ ε := by
  obtain ⟨M,s,h⟩ := choose_scales j e
  refine ⟨M*(2*(s+1)+1)+s,?_⟩
  intro n k r l o
  have w (i) (t : i ∈ range M) := placed (r:=s) (by omega : M*(2*(s+1)+1) ≤ n) t o
  have p := failure (by omega : s ≤ n+r) (fun i t => pad_ball (w i t) _)
    (fun _ _ _ _ v => spaced o _ v)
  rw [card_range] at p
  apply le_trans (chance_mono fair ?_) (p.trans (h _))
  rintro F _ v i t ⟨y,b,u⟩
  exact v ⟨_,w i t,y,fun g => u (near_pad (w i t) g),b⟩

end Planar
end Magnets
