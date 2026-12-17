import Magnets.Planar.Likely

/-! # Stop the open arms at a one-layer outer boundary -/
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

def Thick (I Λ : Region 2) :=
  I ⊆ Λ ∧ ∀ x ∈ I, ∀ y, Near 1 x y → y ∈ Λ

lemma exit_smaller (h : Exit o n T c F) (i : I ⊆ T) : Exit o n I c F := by
  obtain ⟨x,u,z,v,k,s,y,w,m⟩ := h
  exact ⟨x,u,z,v,k,s,y,fun b => w (i b),m⟩

lemma exit_larger (h : Exit o n I c F) (k : F ⊆ G) : Exit o n I c G :=
  grows _ _ _ _ k h

lemma cut_exit (q : Thick I Λ) (l : cube o n ⊆ I) (p : F ⊆ axial B)
    (a : Exit o n I c F) : Exit o n I c (F ∩ axial Λ) := by
  obtain ⟨x,u,z,v,k,s,y,w,m⟩ := a
  have h : inside F Λ ⊆ F ∩ axial Λ := by
    intro e t
    have b := inside_ok _ t
    exact mem_inter.mpr ⟨inside_sub t,mem_axial.mpr
      ⟨⟨b (left_in _),b (right_in _)⟩,(mem_axial.mp (p (inside_sub t))).2⟩⟩
  have f := ReachOut.inner (q.1 (l u)) (q.2 _ (l u) _ (near_step p s)) s
  refine exit_larger ⟨x,u,z,v,k,f,?_⟩ h
  by_cases b : z ∈ I
  · have j := stop_or m b q.1 fun i r a e => q.2 _ r _ (near_step (away_sub.trans p) e)
    obtain ⟨z,t,m⟩ := j.resolve_left fun j => w j.1
    refine ⟨z,t,linked_mono ?_ m⟩
    intro e c
    obtain ⟨a,i⟩ := mem_filter.mp c
    obtain ⟨k,w⟩ := mem_away.mp a
    exact mem_away.mpr ⟨mem_filter.mpr ⟨k,i⟩,w⟩
  exact ⟨z,b,.refl⟩

lemma pad_contains (o : Pt) (n : ℕ) (Λ : Region 2) :
    ∃ N : ℕ, ∀ r ≥ N, Λ ⊆ pad o n r := by
  have h : ∀ᶠ r : ℕ in atTop, ∀ x ∈ Λ, x ∈ pad o n r := by
    rw [eventually_all_finset]
    intro x _
    simp only [mem_pad,eventually_all]
    intro j
    filter_upwards [eventually_ge_atTop (x j-o j).natAbs] with k w
    omega
  exact eventually_atTop.mp h

end Planar
end Magnets
