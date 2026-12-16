import Gibbs.Loop.Size
import Gibbs.Static.PairMix

/-! # Failure of the uniform conclusion on each original family -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}
open Matrix
open scoped Matrix.Norms.L2Operator
variable {K : ℝ}

theorem no_boundary (F : Frame d) (P : Polymer.Scale d 50 480) (v : Real.exp (-K) ≤ P.q) :
    ¬Boundary (family plain (axes F) K) := by
  intro o
  obtain ⟨C,b,j,h,g⟩ := o 2000
  obtain ⟨N,m⟩ := accuracy P v
  obtain ⟨L,k⟩ := exp_eventually_small j h (by norm_num : (0:ℝ) < 1/2)
  let n := N+L+1
  have l : 0 < n := by dsimp [n];omega
  have a := m n (by dsimp [n];omega) F false
  have i : outer F n ⊆ volume d n := hood_sub
  have t : instanceAt F false K n ∈ family plain (axes F) K := ⟨side n,rfl⟩
  have non : (outer F n).Nonempty := (wall_nonempty F n).mono (sub_hood (wall_sub _ _))
  have s : Small (outer F n) (2000*n) := fun _ p _ q => cube_small 0 (side n) _ (i p) _ (i q)
  exact responds l a i ((g n _ t _ i non s).relax le_rfl (k n (by dsimp [n];omega)))

theorem no_clusters (F : Frame d) (P : Polymer.Scale d 50 480) (v : Real.exp (-K) ≤ P.q) :
    ¬Clusters (family (plates F.k) (axes F) K) := by
  rintro ⟨C,b,j,h,g⟩
  obtain ⟨N,m⟩ := accuracy P v
  obtain ⟨L,k⟩ := growth_two d j h
  let n := N+L+1
  have l : 0 < n := by dsimp [n];omega
  have a := m n (by dsimp [n];omega) F true
  have i : band F n 0 ⊆ volume d n := hood_sub
  have y : band F n (side n) ⊆ volume d n := hood_sub
  have t : instanceAt F true K n ∈ family (plates F.k) (axes F) K := ⟨side n,rfl⟩
  obtain ⟨A,B,u,q,w⟩ := correlated l a i y
  obtain ⟨z,f⟩ := present F n
  have e := g _ t _ _ i y z f n (opposite F n l) A B
  have bound := k n (by dsimp [n];omega) _ _ i y
  have bad : (1:ℝ)/2 ≤ 1/4 :=
    w.trans (e.trans ((mul_le_of_le_one_right (by positivity) q).trans
      ((mul_le_of_le_one_right (by positivity) u).trans bound)))
  norm_num at bad

theorem no_robust (F : Frame d) (P : Polymer.Scale d 50 480) (v : Real.exp (-K) ≤ P.q) :
    ¬Robust (family (plates F.k) (axes F) K) :=
  fun h => no_clusters F P v h.clusters


end Gibbs.Loop
