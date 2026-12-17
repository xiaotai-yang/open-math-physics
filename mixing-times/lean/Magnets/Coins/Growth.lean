import Magnets.Coins.Russo

/-! # A uniform lower bound obtained by integrating a differential inequality -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
lemma flag_no {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag,h]
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases u : P
  · rw [flag_yes u,flag_yes (h u)]
  rw [flag_no u]
  unfold flag
  split <;> simp

lemma chance_p (v : p ∈ Set.Icc (0:ℝ) 1) (w : q ∈ Set.Icc (0:ℝ) 1) (h : p ≤ q)
    (a : ∀ F G, F ⊆ G → A F → A G) : chance p K A ≤ chance q K A :=
  expect_monotone (f:=fun F => flag (A F)) v w h fun F _ G _ k => flag_mono (a F G k)

def score (K : Finset α) (A : Finset α → Prop) := rise K (fun F => flag (A F))

lemma score_nonneg (a : ∀ F G, F ⊆ G → A F → A G) (K F : Finset α) :
    0 ≤ score K A F := sum_nonneg fun i _ =>
  sub_nonneg.mpr (flag_mono (a _ _ (subset_insert i F)))

lemma integrated (l : 0 ≤ p) (h : p < q) (k : q < 1)
    (a : ∀ F G, F ⊆ G → A F → A G)
    (y : ∀ t ∈ Set.Ioo p q, 1 - chance t K A ≤ expect t K (score K A)) :
    (q-p)/(1+(q-p)) ≤ chance q K A := by
  have z := sub_pos.mpr h
  have v : p ∈ Set.Icc (0:ℝ) 1 := ⟨l,(h.trans k).le⟩
  have w : q ∈ Set.Icc (0:ℝ) 1 := ⟨l.trans h.le,k.le⟩
  have d (t : ℝ) (c : t < 1) :
      HasDerivAt (fun s => chance s K A) (expect t K (score K A)/(1-t)) t :=
    russo c K _
  obtain ⟨t,j,g⟩ := exists_hasDerivAt_eq_slope (fun s => chance s K A)
    (fun t => expect t K (score K A)/(1-t)) h
    (fun t m => (d t (m.2.trans_lt k)).continuousAt.continuousWithinAt)
    (fun t m => d t (m.2.trans k))
  have u := l.trans j.1.le
  have b := j.2.trans k
  have f := chance_p (K:=K) ⟨u,b.le⟩ w j.2.le a
  have e : 1-chance q K A ≤ (chance q K A-chance p K A)/(q-p) := by
    rw [←g,le_div_iff₀ (by linarith : 0 < 1-t)]
    have o := chance_le_one w K A
    exact (mul_le_of_le_one_right (sub_nonneg.mpr o) (by linarith)).trans
      ((sub_le_sub_left f 1).trans (y t j))
  rw [div_le_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ z).mp e,chance_nn v K A]

end Magnets
