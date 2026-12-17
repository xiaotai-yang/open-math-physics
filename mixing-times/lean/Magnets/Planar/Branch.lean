import Magnets.Planar.Arms

/-!
# Alternating open and closed arms force a branch point after filling the box

Only finite paths are involved. The terminals lie in Λ ∖ I and all
connections tested after deletion are confined to Λ.
-/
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

theorem branch (t : IsCube Λ) (l : I ⊆ Λ) (q : cube o (n+1) ⊆ I)
    (p : F ⊆ axial Λ) (r : G ⊆ axial B) (g : ClosedBy G F)
    (a : Exit o (n+1) I east F) (b : Exit o (n+1) I north F)
    (c : Exit o (n+1) I west F) (w : Exit o n Λ south G)
    (d : Exit o n Λ top G) (u : Exit o n Λ leftSide G) :
    Fork (F ∪ axial (cube o (n+1))) (cube o (n+1)) (Λ \ I) := by
  obtain ⟨x,i,i₀,i₁,k⟩ := horizontal_arm (d:=true) p a
  obtain ⟨y,j,j₀,j₁,h⟩ := north_arm p b
  obtain ⟨z,s,s₀,s₁,m⟩ := horizontal_arm (d:=false) p c
  simp only [if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one] at k h m i₁ j₁ s₁
  obtain ⟨r₀,_,_,v,P⟩ := upper_port r g d
  obtain ⟨r₁,a₁,b₁,E⟩ := bottom_port r g w
  obtain ⟨r₂,a₂,b₂,v₂,W⟩ := side_port r g u
  obtain ⟨σ,H⟩ := E.labels t p P
  obtain ⟨τ,L⟩ := W.labels t p P
  have y₀ := q.trans l
  have f := east_color H y₀ a₁ b₁ i₀ (by omega)
  have r : σ (pos o j (n+1)) = σ (pos o 0 0) := by
    rw [top_fixed H y₀ v (by intro; simp [show (n:ℤ)+1 ≠ 0 by omega]) j₀ j₁]
    exact vertical_fixed H y₀ (.inl rfl) (by omega) le_rfl
  have s' := vertical_fixed H y₀ (.inl rfl) s₀ (by omega)
  have e := north_color L y₀ v a₂ b₂ j₀ j₁
  have n' := west_color L y₀ v₂ s₀ s₁
  refine ⟨joined_open ⟨_,_,rfl⟩ subset_union_right,
    disjoint_left.mpr (fun _ p h => (mem_sdiff.mp p).2 (q h)),?_⟩
  rw [away_open]
  exact ⟨x,y,z,k.attached,h.attached,m.attached,
    H.divide k.1 h.1 (fun a => f (a.trans r)),H.divide k.1 m.1 (fun a => f (a.trans s')),
    L.divide h.1 m.1 (fun a => e (a.trans n'))⟩

end Planar
end Magnets
