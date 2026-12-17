import Magnets.Planar.Read

/-! # Labels are constant along an open exterior connection -/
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

variable {l : Edge 2}

lemma Labels.extend (a : Labels o n Λ F e l σ)
    (h : linked (away F (cube o (n+1))) x y) : σ x = σ y := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    apply ih.trans
    rcases s with m|m
    · obtain ⟨j,r,_⟩ := mem_away.mp m
      exact a.safe _ j (fun k => r (k (left_in _)))
    obtain ⟨j,r,_⟩ := mem_away.mp m
    exact (a.safe _ j (fun k => r (k (left_in _)))).symm

lemma Labels.follow (a : Labels o n Λ F e l σ)
    (h : Route (cube o (n+1)) F x y) : σ x = σ y := by
  obtain ⟨_,w,i,s,k⟩ := h
  apply Eq.trans _ (a.extend k)
  rcases s with m|m
  · exact a.safe _ m (fun k => i (k (right_in _)))
  exact (a.safe _ m (fun k => i (k (left_in _)))).symm

lemma Labels.divide (a : Labels o n Λ F e l σ) (r : Route (cube o (n+1)) F x y)
    (s : Route (cube o (n+1)) F w z) (d : σ x ≠ σ w) :
    ¬ linked (away F (cube o (n+1))) y z :=
  fun h => d ((a.follow r).trans ((a.extend h).trans (a.follow s).symm))

def Arm (Q Λ I : Region 2) (F : Net) (x y : Pt) :=
  Route Q F x y ∧ y ∈ Λ \ I

lemma Arm.attached (h : Arm Q Λ I F x y) : End (F ∪ axial Q) Q (Λ \ I) y := by
  obtain ⟨⟨k,w,_,s,v⟩,m⟩ := h
  exact ⟨m,x,k,linked_mono subset_union_left (linked_symm (.head s (linked_mono away_sub v)))⟩

lemma arm_end (p : F ⊆ axial Λ) (h : Route Q F x y) (v : y ∉ I) : Arm Q Λ I F x y := by
  refine ⟨h,mem_sdiff.mpr ⟨?_,v⟩⟩
  obtain ⟨_,w,_,s,t⟩ := h
  have i : Internal Λ F := fun e m => axial_internal _ _ (p m)
  exact linked_internal i (step_internal i s) (linked_mono away_sub t)

lemma horizontal_arm {d : Bool} (p : F ⊆ axial Λ) (a : Exit o n I (0,d,false) F) :
    ∃ y, ∃ i : ℤ, 0 ≤ i ∧ 2*i ≤ n ∧
      Arm (cube o n) Λ I F (pos o (if d then (n:ℤ) else 0) i) y := by
  obtain ⟨x,y,b,h,k,_,t,v⟩ := tip p a
  simp only [other_zero,Bool.false_eq_true,if_false] at k t v
  have j : pos o (if d then (n:ℤ) else 0) (x 1-o 1) = x := by
    rw [site_eq,pos₀,pos₁]
    exact ⟨v.symm,by omega⟩
  refine ⟨y,_,k,t,?_⟩
  rw [j]
  exact arm_end p h b

lemma north_arm (p : F ⊆ axial Λ) (a : Exit o n I north F) :
    ∃ y, ∃ i : ℤ, 0 ≤ i ∧ 2*i ≤ n ∧ Arm (cube o n) Λ I F (pos o i n) y := by
  obtain ⟨x,y,b,h,k,_,t,v⟩ := tip p a
  simp only [north,other_one,Bool.false_eq_true,if_false,if_true] at k t v
  have j : pos o (x 0-o 0) n = x := by
    rw [site_eq,pos₀,pos₁]
    exact ⟨by omega,v.symm⟩
  refine ⟨y,_,k,t,?_⟩
  rw [j]
  exact arm_end p h b

end Planar
end Magnets
