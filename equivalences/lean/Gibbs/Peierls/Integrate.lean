import Gibbs.Peierls.Grid

/-!
# Every even plaquette pattern is a spin gradient

Integrate along the bottom row, then up each column. Vertical bonds and
the bottom row are automatic. Every next horizontal bond follows from the
plaquette below it.
-/
namespace Gibbs.Peierls
open Finset
variable {n : ℕ}

def along (a : Bool) (f : Index n → Bool) : Index n → Bool :=
  Fin.induction (motive := fun _ => Bool) a (fun i b => b ^^ f i.castSucc)

@[simp] lemma along_zero (a : Bool) (f : Index n → Bool) : along a f 0 = a :=
  Fin.induction_zero _ _

lemma along_next (a : Bool) (f : Index n → Bool) (i : Index n)
    (v : nextI i = i → f i = false) :
    along a f (nextI i) = (along a f i ^^ f i) := by
  induction i using Fin.lastCases with
  | last =>
    have z : nextI (Fin.last n) = Fin.last n := by apply Fin.ext; simp [nextI]
    rw [z,v z];simp
  | cast i => rw [step,along,Fin.induction_succ]

def Square (U : Finset (Bond n)) (i j : Index n) : Prop :=
  ((bit U (hor i j) ^^ bit U (ver i j)) ^^ bit U (ver (nextI i) j)) =
    bit U (hor i (nextI j))

lemma xor_box (a b c d : Bool) :
    (((a ^^ b) ^^ (a ^^ c)) ^^ (b ^^ d)) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma wall_square (σ : Spins n) (i j : Index n) : Square (walls σ) i j := by
  simp only [Square,bit_walls,diff_hor,diff_ver]
  exact xor_box _ _ _ _

def potential (U : Finset (Bond n)) : Spins n := fun p =>
  along (along false (fun i => bit U (hor i 0)) p.1) (fun j => bit U (ver p.1 j)) p.2

variable {U : Finset (Bond n)} {σ : Spins n}

lemma move_vertical (u : U ⊆ walls σ) (i j : Index n) :
    potential U (i,nextI j) = (potential U (i,j) ^^ bit U (ver i j)) := by
  refine along_next _ (fun l => bit U (ver i l)) j ?_
  intro e
  apply bit_false.mpr
  intro g
  have k := (wall_iff σ (ver i j)).mp (u g)
  exact k (congrArg (fun z => σ (i,z)) e.symm)

lemma move_bottom (u : U ⊆ walls σ) (i : Index n) :
    potential U (nextI i,0) = (potential U (i,0) ^^ bit U (hor i 0)) := by
  simp only [potential,along_zero]
  refine along_next _ (fun l => bit U (hor l 0)) i ?_
  intro e
  apply bit_false.mpr
  intro g
  have k := (wall_iff σ (hor i 0)).mp (u g)
  exact k (congrArg (fun z => σ (z,0)) e.symm)

lemma potential_v (u : U ⊆ walls σ) (i j : Index n) :
    diff (potential U) (ver i j) = bit U (ver i j) := by
  rw [diff_ver,move_vertical u]
  simp

lemma potential_h (u : U ⊆ walls σ) (p : ∀ i j, Square U i j) (i j : Index n) :
    diff (potential U) (hor i j) = bit U (hor i j) := by
  induction j using Fin.induction with
  | zero =>
    rw [diff_hor,move_bottom u]
    simp
  | succ j ih =>
    have a := wall_square (potential U) i j.castSucc
    simp only [Square,bit_walls,potential_v u,ih] at a
    rw [← step,a.symm]
    exact p i j.castSucc

theorem integrate (u : U ⊆ walls σ) (p : ∀ i j, Square U i j) :
    walls (potential U) = U := by
  ext ⟨b,i,j⟩
  cases b
  · exact (mem_walls _ (hor i j)).trans ((iff_of_eq (congrArg (· = true)
      (potential_h u p i j))).trans bit_true)
  · exact (mem_walls _ (ver i j)).trans ((iff_of_eq (congrArg (· = true)
      (potential_v u i j))).trans bit_true)

end Gibbs.Peierls
