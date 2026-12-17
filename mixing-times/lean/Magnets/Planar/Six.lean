import Magnets.Planar.Stop
import Magnets.Planar.Tips

/-! # The six events need no independence between open and closed paths -/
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

def OpenThree (o : Pt) (n : ℕ) (I : Region 2) (F : Net) :=
  Exit o n I east F ∧ Exit o n I north F ∧ Exit o n I west F

def ClosedThree (o : Pt) (n : ℕ) (Λ : Region 2) (G : Net) :=
  Exit o n Λ south G ∧ Exit o n Λ top G ∧ Exit o n Λ leftSide G

lemma add_bad {A B : Net → Prop} {a b : ℝ} (u : chance half K (fun F => ¬A F) ≤ a)
    (v : chance half K (fun F => ¬B F) ≤ b) :
    chance half K (fun F => ¬(A F ∧ B F)) ≤ a+b :=
  le_trans (union_bound fair (fun _ _ => not_and_or.mp)) (add_le_add u v)

def Enough (n r : ℕ) (o : Pt) := ∀ c, fails o n r c ≤ 1/12

def exits (K : Net) (o : Pt) (n r : ℕ) (F : Net) :=
  takeBack (axial (sampleBox o n r)) cross (K \ F)

lemma six (q : Thick I Λ) (l : cube o (n+1) ⊆ I)
    (i : I ⊆ pad o (n+1) r) (j : Λ ⊆ pad o n r)
    (m : axial (sampleBox o (n+1) r) ⊆ K)
    (t : (axial (sampleBox o n r)).image cross ⊆ K)
    (a : Enough (n+1) r o) (b : Enough n r o) :
    half ≤ chance half K (fun F =>
      OpenThree o (n+1) I (F ∩ axial Λ) ∧ ClosedThree o n Λ (exits K o n r F)) := by
  have open₃ (c) : chance half K (fun F => ¬Exit o (n+1) I c (F ∩ axial Λ)) ≤ 1/12 := by
    refine le_trans ?_ (a c)
    rw [fails,←chance_restrict half m]
    refine chance_mono fair fun F _ u h => u ?_
    exact exit_larger (cut_exit q l inter_subset_right (exit_smaller h i))
      (inter_subset_inter inter_subset_left (Subset.refl _))
  have closed₃ (c) : chance half K (fun F => ¬Exit o n Λ c (exits K o n r F)) ≤ 1/12 := by
    refine le_trans ?_ (b c)
    rw [fails,←closed_pulled (cross_inj _) t]
    exact chance_mono fair fun _ _ u h => u (exit_smaller h j)
  have e := add_bad (add_bad (open₃ east) (add_bad (open₃ north) (open₃ west)))
    (add_bad (closed₃ south) (add_bad (closed₃ top) (closed₃ leftSide)))
  rw [chance_not] at e
  apply le_trans (show half ≤ 1 - ((1/12+(1/12+1/12)) + (1/12+(1/12+1/12))) by norm_num [half])
  exact sub_le_comm.mp e

end Planar
end Magnets
