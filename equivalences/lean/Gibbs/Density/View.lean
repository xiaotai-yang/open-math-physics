import Gibbs.Geometry.Cubes
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! # Orienting each coordinate toward a nearest witness -/
noncomputable section
open Finset
namespace Gibbs.Density
variable {r s n t l h N R : ℕ} {Λ I W S D U : Region 2} {x y z a : Site 2}
abbrev Sign := Fin 2 → Bool

def facing (p : Sign) (x : Site 2) (i : Fin 2) :=
  if p i then x i else -(x i)

lemma viewed (k : Near r x y) (p : Sign) (i : Fin 2) :
    facing p x i - r ≤ facing p y i ∧ facing p y i ≤ facing p x i + r := by
  have q := k i
  unfold facing
  split <;> omega

lemma equal {p : Sign} (w : ∀ i, facing p x i = facing p y i) : x = y := by
  funext i
  have h := w i
  unfold facing at h
  split at h <;> omega

def Sees (r : ℕ) (I : Region 2) (x : Site 2) (p : Sign) :=
  ∃ a ∈ I, ∀ i, facing p x i ≤ facing p a i ∧ facing p a i ≤ facing p x i + r

lemma orient (u : x ∈ hood Λ I r) : ∃ p, Sees r I x p := by
  obtain ⟨-,a,h,w⟩ := mem_hood.mp u
  refine ⟨fun i => decide (x i ≤ a i),a,h,fun i => ?_⟩
  have k := w i
  simp only [facing,decide_eq_true_eq]
  split <;> omega

lemma Sees.forward {p : Sign} (u : Sees (t+h) I x p) (v : y ∈ Λ)
    (k : Near t x y) (b : ∀ i, facing p x i + h ≤ facing p y i) :
    y ∈ hood Λ I t := by
  obtain ⟨a,w,f⟩ := u
  refine mem_hood.mpr ⟨v,a,w,fun i => ?_⟩
  have c := b i
  have e := f i
  have l := k i
  unfold facing at c e
  cases hp : p i <;> simp [hp] at c e <;> omega

end Gibbs.Density
