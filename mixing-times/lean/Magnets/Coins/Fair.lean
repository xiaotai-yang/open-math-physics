import Magnets.Coins.Event
import Magnets.Coins.Relabel

/-! # A dual bond is present when its primal bond is absent -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

def half : ℝ := 1/2
lemma half_pos' : 0 < half := by unfold half; norm_num
lemma fair : half ∈ Set.Icc (0:ℝ) 1 := by norm_num [half]

lemma expect_compl (K : Finset α) (f : Finset α → ℝ) :
    expect half K (fun F => f (K \ F)) = expect half K f := by
  induction K using Finset.induction_on generalizing f with
  | empty => simp [expect_empty]
  | @insert i K m ih =>
    rw [expect_insert m,expect_insert m]
    have a : expect half K (fun F => f (insert i K \ F)) =
        expect half K (fun F => f (insert i F)) := by
      apply Eq.trans _ (ih (fun F => f (insert i F)))
      refine expect_congr _ fun F h => congrArg f ?_
      ext x
      have b : i ∉ F := fun k => m (h k)
      simp only [Finset.mem_sdiff,mem_insert]
      by_cases y : x = i <;> simp [y,b]
    have b : expect half K (fun F => f (insert i K \ insert i F)) = expect half K f := by
      apply Eq.trans _ (ih f)
      refine expect_congr _ fun F h => congrArg f ?_
      ext x
      simp only [Finset.mem_sdiff,mem_insert]
      by_cases y : x = i <;> simp [y,m]
    rw [a,b,show 1-half = half by unfold half; norm_num,add_comm]

variable {β : Type*} [DecidableEq β] {r : α → β} {Z : Finset β}

def takeBack (K : Finset α) (r : α → β) (Z : Finset β) :=
  K.filter fun i => r i ∈ Z

omit [DecidableEq α] in
lemma mem_takeBack : i ∈ takeBack K r Z ↔ i ∈ K ∧ r i ∈ Z := mem_filter

lemma pulled (a : Set.InjOn r K) (k : K.image r ⊆ Z) (A : Finset α → Prop) :
    chance half Z (fun B => A (takeBack K r B)) = chance half K A := by
  let f (B : Finset β) := A (takeBack K r B)
  apply Eq.trans _ (chance_restrict half k f |>.trans _)
  · refine chance_iff _ fun B _ => ?_
    unfold f
    have i : takeBack K r (B ∩ K.image r) = takeBack K r B := by
      ext x
      simp only [mem_takeBack,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_image_of_mem _ h.1⟩⟩
    rw [i]
  rw [chance_eq,expect_image a]
  refine expect_congr _ fun F m => ?_
  have g : takeBack K r (F.image r) = F := by
    ext i
    constructor
    · intro h
      obtain ⟨l,o⟩ := mem_takeBack.mp h
      obtain ⟨x,n,s⟩ := mem_image.mp o
      exact (a (m n) l s) ▸ n
    exact fun h => mem_takeBack.mpr ⟨m h,mem_image_of_mem _ h⟩
  unfold f
  rw [g]
  rfl

lemma closed_pulled (a : Set.InjOn r K) (k : K.image r ⊆ Z) (A : Finset α → Prop) :
    chance half Z (fun B => A (takeBack K r (Z \ B))) = chance half K A :=
  (expect_compl Z (fun B => flag (A (takeBack K r B)))).trans (pulled a k A)

end Magnets
