import Magnets.Coins.Event
import Magnets.Coins.Product
import Magnets.Chance.Retention

/-! # The bond threshold of the one-dimensional column base

A path that reaches outside the radius-r interval contains r prescribed
bonds on its right or on its left. The two directions cost at most
2 p^r in all, which gives the threshold directly in the finite-arm convention.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter
namespace Line
variable {x y : Site 1} {F : Finset (Edge 1)} {Λ : Region 1} {p : ℝ}

def bond (b : ℤ) : Edge 1 := (fun _ => b, fun _ => b+1)

lemma side (v : F ⊆ axial Λ) (z : (x,y) ∈ F) (b : ℤ) (m : bond b ∉ F) :
    x 0 ≤ b ↔ y 0 ≤ b := by
  obtain ⟨i,h⟩ := (mem_axial.mp (v z)).2
  change y = step x i at h
  subst y
  have q : x 0 ≠ b := by
    intro e
    apply m
    convert z using 1
    apply Prod.ext
    · funext j
      have a : j = 0 := Subsingleton.elim _ _
      simpa [a,bond] using e.symm
    · funext j
      have a : j = 0 := Subsingleton.elim _ _
      have u : i = 0 := Subsingleton.elim _ _
      simp [a,u,step,bond,e]
  have u : i = 0 := Subsingleton.elim _ _
  simp [u,step]
  omega

lemma same (v : F ⊆ axial Λ) (z : linked F x y) (b : ℤ) (m : bond b ∉ F) :
    x 0 ≤ b ↔ y 0 ≤ b := by
  induction z with
  | refl => rfl
  | tail _ h ih =>
    rcases h with w|w
    · exact ih.trans (side v w b m)
    · exact ih.trans (side v w b m).symm

lemma run (r : ℕ) (f : ℕ → ℤ) (a : Function.Injective f) (v : p ∈ Set.Icc (0:ℝ) 1)
    (K : Finset (Edge 1)) :
    chance p K (fun F => ∀ i < r, bond (f i) ∈ F) ≤ p^r := by
  let L := (range r).image (fun i => bond (f i))
  have q : L.card = r := by
    unfold L
    rw [card_image_of_injective,card_range]
    intro i j h
    exact a (congrFun (congrArg Prod.fst h) 0)
  by_cases s : L ⊆ K
  · conv_rhs => rw [←q,←all_drawn]
    rw [←expect_restrict p s]
    refine expect_le v ?_
    intro F _
    by_cases h : ∀ i < r, bond (f i) ∈ F
    · have e : L ⊆ F := image_subset_iff.mpr (fun i g => h i (mem_range.mp g))
      rw [if_pos h,inter_eq_right.mpr e,if_pos rfl]
    · simp [h]; split <;> norm_num
  refine le_trans ?_ (pow_nonneg v.1 r)
  rw [←expect_const p K 0]
  refine expect_le v ?_
  intro F z
  have h : ¬∀ i < r, bond (f i) ∈ F := by
    intro t
    exact s (image_subset_iff.mpr (fun i g => z (t i (mem_range.mp g))))
  simp [h]

lemma finite_arm (r : ℕ) (v : p ∈ Set.Icc (0:ℝ) 1) (Λ : Region 1) :
    chance p (axial Λ) (arm r) ≤ p^r + p^r := by
  have h := run r (fun i => (i:ℤ)) (fun _ _ e => by dsimp at e; omega) v (axial Λ)
  have g := run r (fun i => -(i:ℤ)-1) (fun _ _ e => by dsimp at e; omega) v (axial Λ)
  refine le_trans (union_bound v ?_) (add_le_add h g)
  rintro F w ⟨y,t,m⟩
  have a : y 0 < -(r:ℤ) ∨ (r:ℤ) < y 0 := by
    by_contra! e
    apply m
    intro i
    have u : i = 0 := Subsingleton.elim _ _
    simpa [u] using e
  rcases a with a|a
  · right
    intro i k
    by_contra e
    have b := same w t _ e
    simp only [Pi.zero_apply] at b
    omega
  · left
    intro i k
    by_contra e
    have b := same w t _ e
    simp only [Pi.zero_apply] at b
    omega

end Line

theorem pc_one : pc 1 = 1 := by
  refine le_antisymm (pc_le_one _) (le_csInf (Set.insert_nonempty _ _) ?_)
  rintro p (rfl|⟨v,δ,h,e⟩)
  · exact le_rfl
  by_contra! t
  have w := tendsto_pow_atTop_nhds_zero_of_lt_one v.1 t
  obtain ⟨r,m⟩ := ((w.add w).eventually (gt_mem_nhds (show 0+0 < δ by simpa))).exists
  exact m.not_ge ((e r).trans (Line.finite_arm r v _))

end Magnets
