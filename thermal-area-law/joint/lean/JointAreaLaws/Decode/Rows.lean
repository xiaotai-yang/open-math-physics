import JointAreaLaws.Decode.Dependence

/-! A conditional-information inequality for a rectangular array of
systems. Inter-row entanglement and correlations are allowed. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset Equiv CkgGap Plane

def array (I A B C : Type) :
    (((I → A) × (I → B)) × (I → C)) ≃ (I → ((A × B) × C)) :=
  (Equiv.prodCongr (together I A B) (Equiv.refl _)).trans (together I _ _)

variable {I A B C : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  (ρ : State (I → ((A × B) × C)))

def orientEach := ρ.relabel (copies I (Equiv.prodAssoc A B C).symm)

theorem row_orient (i : I) : (row (orientEach ρ) i).mat = (orient (row ρ i)).mat :=
  row_relabel _ _ _

theorem array_front : (left (ρ.relabel (array I A B C))).mat =
    ((front ρ).relabel (together I A B)).mat := by
  simp only [front,separate,left_mat,State.relabel_mat];rfl

theorem array_middle : (right (left (ρ.relabel (array I A B C)))).mat =
    (back (front ρ)).mat := by
  rw [right_mat,array_front];exact (right_mat _).symm

theorem array_outer : (right (orient (ρ.relabel (array I A B C)))).mat =
    ((back (orientEach ρ)).relabel (together I B C)).mat := by
  simp only [back,separate,orientEach,orient,right_mat,State.relabel_mat];rfl

theorem outer_row (i : I) : (right (row (orientEach ρ) i)).mat =
    (right (orient (row ρ i))).mat := by rw [right_mat,row_orient,right_mat]

theorem center_row (i : I) : (right (row (front ρ) i)).mat =
    (right (left (row ρ i))).mat := by rw [right_mat,row_front,right_mat]

theorem conditional_exact :
    conditional (ρ.relabel (array I A B C)) =
    (∑ i, conditional (row ρ i)) - dependence (front ρ) - dependence (back (orientEach ρ)) +
      dependence (back (front ρ)) + dependence ρ := by
  rw [conditional,S_congr (array_front ρ),S_congr (array_middle ρ),S_congr (array_outer ρ),
    S_relabel,S_relabel,S_relabel,entropy_front,entropy_back,entropy_back]
  simp_rw [S_congr (outer_row ρ _),S_congr (center_row ρ _)]
  simp only [conditional,dependence,sum_sub_distrib,sum_add_distrib]
  ring

variable [Nonempty A] [Nonempty B] [Nonempty C]

theorem conditional_rows (hp : ρ.Faithful) :
    (∑ i, conditional (row ρ i)) - dependence ρ ≤ conditional (ρ.relabel (array I A B C)) := by
  have hu := front_dep hp
  have hv := back_dep (ρ := orientEach ρ) (fun _ => hp _)
  have ht := dependence_nn (back_faithful (front_faithful hp))
  have he : dependence (orientEach ρ) = dependence ρ := dependence_relabel _ _
  rw [conditional_exact]
  linarith

end JointAreaLaws.Decode
