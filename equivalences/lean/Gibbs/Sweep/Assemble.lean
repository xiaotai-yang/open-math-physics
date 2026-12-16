import Gibbs.Sweep.Protect
import Gibbs.Sweep.Allowances

/-! # Assembling the exceptional set and the list of protected pieces -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Tiling Screen

def factor (R w : ℕ) := Tiling.factor (20*width R) (3*w)

theorem assemble {E : Exterior H.sites Z} {A t : ℕ}
    (a : Allow R B τ η δ p θ) (j : 0 < η) (g : 0 < δ) (z : τ ≤ 1) (v : R ≤ w)
    (s : S = hood H.sites I t) (q : W = hood H.sites I (t+width R))
    (k : Selected H.target (changed H E) f S W U R r w B θ η) (u : ∀ x, 0 ≤ f x)
    (y : hood H.sites U (Screen.radius (Tiling.factor A (3*w)) b L) ⊆ Z)
    (m : Packed U (candidates S W U f δ)
      (good H E (Screen.radius (Tiling.factor A (3*w)) b L) δ) A b (3*w) N L p) :
    ∃ V D : Region 2, Layout H E U V D R (Tiling.factor A (3*w)) b N L η δ ∧
      (V.card:ℝ) ≤ (4*B+1)*r ∧ (D.card:ℝ) ≤ 3*τ*r := by
  obtain ⟨l,h,c,d,o,e,t'⟩ := m
  have h₁ := k.fringe j a.new
  have h₂ := k.faults u g a.high
  have h₃ := k.remainder e a.frac.le a.missed
  refine ⟨edges H.sites S W U R,except H.sites S W U d R f δ,?_,
    k.edges_size h₁ z,except_size h₁ h₂ h₃⟩
  have w' : W ⊆ H.sites := by rw [q]; exact hood_sub
  have h' := (sdiff_subset : W \ S ⊆ W).trans w'
  have r' : fringe H.sites W U R ⊆ H.sites := hood_sub
  refine ⟨?_,union_subset h' r',
    union_subset r' (union_subset ((filter_subset _ _).trans h') (o.trans (candidate_subset.trans h'))),
    y,l,c.trans hood_sub,h,k.protect s q v t'⟩
  have x := k.outer
  rw [q] at x
  rw [edges,s,q]
  exact edge x

end Gibbs.Sweep
