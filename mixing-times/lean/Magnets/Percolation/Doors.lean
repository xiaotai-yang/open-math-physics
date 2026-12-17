import Magnets.Percolation.Refresh

/-! # Exits from a cluster stopped at the boundary of a finite set -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def Door (Q W : Region d) (e : Edge d) := ¬ends e ⊆ Q ∧ touches W e

instance (Q W : Region d) (e : Edge d) : Decidable (Door Q W e) := by
  unfold Door touches
  infer_instance

def doors (Q : Region d) (x : Site d) (K F : Finset (Edge d)) :=
  K.filter (Door Q (cluster Q F x))

def exits (Q : Region d) (x : Site d) (F : Finset (Edge d)) := doors Q x F F

lemma mem_doors : e ∈ doors Q x K F ↔ e ∈ K ∧ Door Q (cluster Q F x) e := mem_filter

lemma exits_le (m : F ⊆ K) (Q : Region d) (x : Site d) :
    exits Q x F ⊆ doors Q x K F := filter_subset_filter _ m

lemma touch_mono (a : I ⊆ W) (b : touches I e) : touches W e := b.imp (@a _) (@a _)

lemma exits_mono (m : F ⊆ G) (Q : Region d) (x : Site d) :
    exits Q x F ⊆ exits Q x G := by
  intro e k
  obtain ⟨u,a,b⟩ := mem_doors.mp k
  exact mem_doors.mpr ⟨m u,a,touch_mono (cluster_mono m _ _) b⟩

lemma inside_inter (u : F ⊆ K) (Q : Region d) :
    F ∩ inside K Q = inside F Q := by
  ext e
  simp only [inside,mem_inter,mem_filter]
  exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k => ⟨k.1,u k.1,k.2⟩⟩

lemma doors_eq (a : inside F Q = inside G Q) (K : Finset (Edge d)) (x : Site d) :
    doors Q x K F = doors Q x K G := by unfold doors cluster; rw [a]

lemma doors_inside (u : F ⊆ K) (Q : Region d) (x : Site d) :
    doors Q x K (F ∩ inside K Q) = doors Q x K F := by
  apply doors_eq
  rw [inside_inter u,inside_eq inside_ok]

lemma doors_refresh (u : F ⊆ K) (v : G ⊆ inside K Q) (x : Site d) :
    doors Q x K (replacePart (inside K Q) F G) = doors Q x K G := by
  apply doors_eq
  rw [←inside_inter (replace_sub inside_sub u v),replace_in v,
    inside_eq (show Internal Q G from fun e m => inside_ok e (v m))]

def children (Q : Region d) (x : Site d) (F : Finset (Edge d)) : ℝ :=
  (exits Q x F).card

lemma children_mono (p₀ : p ∈ Set.Icc (0:ℝ) 1) (q₀ : q ∈ Set.Icc (0:ℝ) 1)
    (l : p ≤ q) (K : Finset (Edge d)) (Q : Region d) (x : Site d) :
    expect p K (children Q x) ≤ expect q K (children Q x) :=
  expect_monotone p₀ q₀ l fun _ _ _ _ b => Nat.cast_le.mpr (card_le_card (exits_mono b Q x))

end Percolation
end Magnets
