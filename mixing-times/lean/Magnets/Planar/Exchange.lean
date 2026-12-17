import Magnets.Planar.Rotate

/-! # The eight half-side probabilities coincide -/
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

variable {l : Port} {φ : Pt → Pt}

lemma sends (o : Pt) (n r : ℕ) (c l : Port) :
    (axial (pad o n r)).image (send (turn o n c l)) ⊆ axial (pad o n r) := by
  intro u h
  obtain ⟨e,i,rfl⟩ := mem_image.mp h
  obtain ⟨⟨a,b⟩,k⟩ := mem_axial.mp i
  have t := turn_adj o n c l (x:=e.1) (y:=e.2) (.inl k)
  unfold send
  split
  · rename_i u
    exact mem_axial.mpr ⟨⟨turn_pad.mpr a,turn_pad.mpr b⟩,u⟩
  rename_i u
  exact mem_axial.mpr ⟨⟨turn_pad.mpr b,turn_pad.mpr a⟩,t.resolve_left u⟩

lemma send_step (φ : Pt → Pt) (h : stepIn F x y) :
    stepIn (F.image (send φ)) (φ x) (φ y) := by
  have g {a b : Pt} (m : (a,b) ∈ F) : stepIn (F.image (send φ)) (φ a) (φ b) := by
    have s := mem_image_of_mem (send φ) m
    rcases left_right φ (a,b) with k|k <;> rw [k] at s
    · exact .inl s
    exact .inr s
  exact h.elim g (fun h => step_symm (g h))

lemma turn_exit (l : Port) (h : Exit o n (pad o n r) c F) :
    Exit o n (pad o n r) l (F.image (send (turn o n c l))) := by
  let φ := turn o n c l
  obtain ⟨x,i,z,j,u,a,y,v,m⟩ := h
  refine ⟨φ x,turn_cube.mpr i,φ z,mt turn_cube.mp j,turn_gate u _,
    send_step φ a,φ y,mt turn_pad.mp v,?_⟩
  have e := Relation.ReflTransGen.lift φ (fun _ _ => send_step φ) m
  refine linked_mono ?_ e
  intro l b
  obtain ⟨w,p,rfl⟩ := mem_image.mp b
  obtain ⟨t,g,k⟩ := mem_away.mp p
  refine mem_away.mpr ⟨mem_image_of_mem _ t,?_⟩
  rcases left_right φ w with r|r <;> rw [r]
  · exact ⟨mt turn_cube.mp g,mt turn_cube.mp k⟩
  exact ⟨mt turn_cube.mp k,mt turn_cube.mp g⟩

def fails (o : Pt) (n r : ℕ) (c : Port) :=
  chance half (axial (sampleBox o n r)) (fun F => ¬ Exit o n (pad o n r) c F)

lemma fails_le (o : Pt) (n r : ℕ) (c l : Port) : fails o n r l ≤ fails o n r c := by
  unfold fails
  rw [chance_not,chance_not]
  apply sub_le_sub_left
  rw [chance_eq,chance_eq]
  apply compare_image fair (send_inj (turn_inj o n c l) _)
  intro F m G _ b
  have z : F.image (send (turn o n c l)) ⊆ axial (sampleBox o n r) :=
    (image_mono _ m).trans (sends o n _ c l)
  rw [inter_eq_left.mpr z] at b
  exact flag_mono fun h => grows _ _ _ _ b (turn_exit l h)

lemma fails_eq (o : Pt) (n r : ℕ) (c l : Port) : fails o n r l = fails o n r c :=
  le_antisymm (fails_le ..) (fails_le ..)

end Planar
end Magnets
