import Magnets.Twin.Scan
import Magnets.Spin.Geometry

/-! # Cutwidth with respect to a site order -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

def Cut (W : Region d) (e : Edge d) : Prop := ¬ (e.1 ∈ W ↔ e.2 ∈ W)

instance (W : Region d) (e : Edge d) : Decidable (Cut W e) := by unfold Cut;infer_instance

lemma not_cut (k : ¬ Cut W e) : ends e ⊆ W ∨ Disjoint (ends e) W := by
  have p := not_not.mp k
  by_cases h : e.1 ∈ W
  · exact .inl (by simpa only [ends,insert_subset_iff,singleton_subset_iff] using And.intro h (p.mp h))
  exact .inr (by simpa only [ends,disjoint_insert_left,disjoint_singleton_left] using And.intro h (mt p.mpr h))

def cuts (E : Finset (Edge d)) (W : Region d) := E.filter (Cut W)

def Width (Λ : Region d) (E : Finset (Edge d)) (b : ℝ) :=
  Scan (fun W => ((cuts E W).card:ℝ) ≤ b) Λ

lemma Width.mono (u : Width Λ E b) (a : F ⊆ E) (e : b ≤ B) :
    Width Λ F B := by
  apply Scan.mono u
  intro U _ k
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter (Cut U) a))).trans (k.trans e)

lemma Width.crude (Λ : Region d) (E : Finset (Edge d)) :
    Width Λ E E.card := Scan.trivial _ (fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

lemma cut_count (E : Finset (Edge d)) (W : Region d) (x : ℝ) :
    (∑ e : E, if Cut W e.val then x else 0) = (cuts E W).card * x := by
  rw [← sum_subtype E (fun _ => Iff.rfl) (fun e => if Cut W e then x else 0),
    ← sum_filter,sum_const,nsmul_eq_mul]
  rfl
end Magnets
