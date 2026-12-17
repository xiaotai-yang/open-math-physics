import Gibbs.Open3.Propagation

/-! # A row of vertical edges in the bottom layer -/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}
namespace Propagation
variable {i : Fin d} {l : ℤ} {ε : ℝ}
open Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge
open Gibbs.Open3.Slab
variable {W : Box d} {I : Finset (Fin d)} {p q : Site d} {j : Fin d} {c : ℂ}
  {f g : Bits Λ → ℂ}

variable {S : Slab d} {T m : ℕ} {C : Region d} {g₀ : Scales d} {b r : ℝ}
  {a₀ a₁ : S.sites}

def position (S : Slab d) (q : ℤ) : Site d :=
  fun i => if i = S.F.i then q else if i = S.F.k then 1 else 0

@[simp] lemma position_i (S : Slab d) (q : ℤ) : position S q S.F.i = q := by simp [position]
@[simp] lemma position_j (S : Slab d) (q : ℤ) : position S q S.F.j = 0 := by
  simp [position,S.F.ij.symm,S.F.jk]
@[simp] lemma position_k (S : Slab d) (q : ℤ) : position S q S.F.k = 1 := by
  simp [position,S.F.ik.symm]

lemma relocate (S : Slab d) (p q : ℤ) :
    update (position S p) S.F.i q = position S q := by
  funext j
  by_cases h : j = S.F.i
  · subst j;simp
  simp [position,h]

lemma at_edge (h : S.y = 0) (a : Both S) (k : 2*m ≤ S.w) :
    isEdge S.grid S.dirs (position S (2*m)) := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases u : i = S.F.k
    · subst i
      rw [position_k]
      exact Or.inr (first_layer a)
    by_cases t : i = S.F.i
    · subst i
      rw [position_i]
      refine Or.inl ⟨⟨by omega,?_⟩,not_false⟩
      change S.lip S.F.i ≤ _ ∧ _ ≤ S.top S.F.i
      rw [low_i,high_i,h,Pi.zero_apply]
      omega
    apply Or.inl
    simp [Line.free,Line.vertex,Line.allows,position,grid,lip,top,t,u,h]
    split <;> omega
  simp [degree,dirs,Loop.axes,filter_insert,filter_singleton]

lemma at_tile (h : S.y = 0) (k : 2*(m+1) ≤ S.w) :
    (S.grid S.F.i).edge (position S (2*m+1) S.F.i) := by
  rw [position_i]
  change _ ∧ S.lip S.F.i < _ ∧ _ < S.top S.F.i
  rw [low_i,high_i,h,Pi.zero_apply]
  omega

def rowSite (S : Slab d) (h : S.y = 0) (a : Both S) (m : ℕ) : S.sites :=
  if k : 2*m ≤ S.w then ⟨_,S.holds _ (at_edge h a k).1⟩
  else ⟨_,S.holds _ (at_edge (m := 0) h a (by omega)).1⟩

lemma row_value (h : S.y = 0) (a : Both S) (k : 2*m ≤ S.w) :
    (rowSite S h a m).val = position S (2*m) := by rw [rowSite,dif_pos k]

lemma consecutive (h : S.y = 0) (a : Both S) (k : 2*(m+1) ≤ S.w) :
    Link S.grid S.dirs S.F.i (position S (2*m+1)) (rowSite S h a m) (rowSite S h a (m+1)) := by
  have l : 2*m ≤ S.w := by omega
  refine ⟨?_,S.mem_i,at_tile h k,?_,?_,?_,?_⟩
  · have u := at_edge h a l
    have v := u.1.update (i := S.F.i) (Or.inr (at_tile h k))
    rw [position_i,relocate] at v
    exact S.holds _ v
  · rw [backward,position_i,relocate,row_value h a l]
    congr 1
    omega
  · rw [forward,position_i,relocate,row_value h a k]
    congr 1
  · rw [row_value h a l];exact at_edge h a l
  rw [row_value h a k];exact at_edge h a k

theorem spread (v : Layout S T n C) (h : S.y = 0) (g : Scales d) (p : 0 < ε) (b r : ℝ)
    (k : 2*(m+1) ≤ S.w) :
    ¬ Commute (nested (S.tuned C g ε b r).energy.mat (X (rowSite S h v.both 0)) (2*m+1))
      (X (rowSite S h v.both (m+1))) := by
  apply (tuned_form v g p b r).row (rowSite S h v.both)
  intro j l
  have t := consecutive (m := j) h v.both (by omega)
  exact ⟨t.reach,S.mem_edge.mpr t.right,diagonal_coupled t⟩

theorem no_presentation (v : Layout S T n C) (h : S.y = 0)
    (g : Scales d) (p : 0 < ε) (b r : ℝ) (k : 2*(R+1) ≤ S.w) :
    ¬ CommutingPresentation (S.tuned C g ε b r).energy.mat R := by
  intro e
  apply spread v h g p b r k
  apply e.confined
  intro u
  have j := u S.F.i
  rw [row_value h v.both (by omega : 2*0 ≤ S.w),row_value h v.both k,position_i,position_i] at j
  omega

end Propagation
end Gibbs.Open3
