import Magnets.Chance.Retention
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The continuous disorder law
First sample the retained edge set. Independent auxiliary variables in
[0,1] give uniform exchange on [-1,1] by the affine change of variable.
Using outer probability for the failure set also covers arbitrary tests.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}

open MeasureTheory

def uniform01 : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance uniform01_prob : IsProbabilityMeasure uniform01 where
  measure_univ := by rw [uniform01,Measure.restrict_apply_univ,Real.volume_Icc]; norm_num

def draws (K : Finset α) : Measure (K → ℝ) := Measure.pi (fun _ => uniform01)

instance draws_prob (K : Finset α) : IsProbabilityMeasure (draws K) := by
  unfold draws
  infer_instance

def read (K : Finset α) (x : K → ℝ) (i : α) :=
  if h : i ∈ K then
    if x ⟨i,h⟩ ∈ Set.Icc (0:ℝ) 1 then 2*x ⟨i,h⟩ - 1 else 0
  else 0

lemma read_bound (K : Finset α) (x : K → ℝ) (i : α) : |read K x i| ≤ 1 := by
  unfold read
  split_ifs with _ h
  · exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  all_goals simp

lemma read_value (x : K → ℝ) {i : α} (h : i ∈ K)
    (g : x ⟨i,h⟩ ∈ Set.Icc (0:ℝ) 1) : read K x i = 2*x ⟨i,h⟩ - 1 := by
  rw [read,dif_pos h,if_pos g]

def joint (p : ℝ) (K : Finset α) (A : Finset α → (α → ℝ) → Prop) :=
  expect p K fun F => (draws K).real {x | A F (read K x)}

variable {A B : Finset α → (α → ℝ) → Prop}

lemma joint_mono (h : p ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ F ⊆ K, ∀ j, (∀ e, |j e| ≤ (1:ℝ)) → A F j → B F j) :
    joint p K A ≤ joint p K B :=
  expect_le h fun F m => measureReal_mono (fun x => k _ m _ (read_bound K x))

lemma joint_union {C : Finset α → (α → ℝ) → Prop} (h : p ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ F ⊆ K, ∀ j, A F j → B F j ∨ C F j) :
    joint p K A ≤ joint p K B + joint p K C := by
  unfold joint
  rw [← expect_add]
  apply expect_le h
  intro F m
  exact le_trans (measureReal_mono (fun x hx => k F m (read K x) hx))
    (measureReal_union_le _ _)

lemma joint_discrete (p : ℝ) (K : Finset α) (A : Finset α → Prop) :
    joint p K (fun F _ => A F) = chance p K A := by
  unfold joint chance
  congr 1
  funext F
  by_cases h : A F
  · simp [h,probReal_univ]
  · simp [h]

end Magnets
