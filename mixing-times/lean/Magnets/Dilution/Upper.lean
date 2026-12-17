import Magnets.Dilution.Scale

/-! # Probabilistic upper bounds for both easy-axis magnets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

lemma axis_weights (E : Finset (Edge d)) (K g : ℝ) :
    LocalWeights E (anisotropic K g) 0 (|K|+|g|) ∧
    LocalWeights E (anisotropic K 0) (-g) (|K|+|g|) := by
  have k := abs_nonneg K
  have j := abs_nonneg g
  constructor <;> constructor
  · intro e h a
    unfold anisotropic
    split <;> rw [abs_neg] <;> linarith
  · rw [abs_zero]; exact add_nonneg k j
  · intro e h a
    unfold anisotropic
    split <;> rw [abs_neg] <;> simp [add_nonneg k j]
  rw [abs_neg]; exact le_add_of_nonneg_left k

lemma piece_time (l : Law) (u : 2 ≤ d) (b : 0 ≤ J) (v : 0 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {E : Finset (Edge d)} {w : Coupling d} {h : ℝ},
      E ⊆ axial (box d n) → LocalWeights E w h J → 1 ≤ log (volume d n) →
      SmallPieces l (box d n) E (m * log (volume d n)) →
      Upper (magnet (box_cube d n) E w h) (threshold l d n C) := by
  cases l with
  | iid =>
    obtain ⟨C,c,g⟩ := sparse_upper u b v
    refine ⟨C,c,?_⟩
    intro n E w h e k x y
    rw [←box_volume] at x y
    rw [threshold,←box_volume]
    exact g _ e k x y
  | column =>
    obtain ⟨C,c,g⟩ := thin_upper d b v
    refine ⟨C,c,?_⟩
    intro n E w h e k x y
    rw [←box_volume] at x y
    rw [threshold,←box_volume]
    exact g _ e k x y

/-- No temperature or anisotropy restriction is needed for these upper bounds. -/
theorem easy_upper (u : 2 ≤ d) (h : 0 ≤ p) (t : p < pc (directions l d)) (a : 0 < A)
    (K g : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ log (volume d n) → ∀ r : Anisotropy,
      chance p (keys (box d n) l)
        (fun F => ¬Upper (sample d n l r K g F) (threshold l d n C)) ≤
        (volume d n)^(-A) := by
  obtain ⟨m,v,w⟩ := pieces u h t a
  obtain ⟨C,c,z⟩ := piece_time l u (add_nonneg (abs_nonneg K) (abs_nonneg g)) v.le
  refine ⟨C,c,fun n j r => le_trans (chance_mono ⟨h,t.le.trans (pc_le_one _)⟩ ?_) (w n j)⟩
  intro F _ e s
  apply e
  have l₀ := retained_subset (box d n) l F
  have b := axis_weights (retained (box d n) l F) K g
  cases r
  · exact z l₀ b.1 j s
  · exact z l₀ b.2 j s

end Magnets
