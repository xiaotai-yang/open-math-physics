import Magnets.Planar.Scan

/-! # Two pairs of dual arms distinguish three primal ports -/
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

variable {r₀ r₁ r₂ : ℤ}

lemma top_fixed (h : Labels o n Λ F e (hor (pos o r₀ (n+1))) σ)
    (b : cube o (n+1) ⊆ Λ) (p : (n:ℤ) ≤ 2*r₀)
    (q : ∀ j, hor (pos o j (n+1)) ≠ e)
    (i : 0 ≤ u) (j : 2*u ≤ n+1) :
    σ (pos o u (n+1)) = σ (pos o 0 (n+1)) := by
  refine fixed (fun z => σ (pos o z (n+1))) i fun w k t => ?_
  rw [horizontal h b (.inr rfl) k (by omega)]
  simp [q,show w ≠ r₀ by omega]

lemma vertical_fixed (h : Labels o n Λ F (hor (pos o r₁ 0)) (hor (pos o r₀ (n+1))) σ)
    (b : cube o (n+1) ⊆ Λ) (k : u = 0 ∨ u = n+1)
    (i : 0 ≤ v) (j : v ≤ n+1) :
    σ (pos o u v) = σ (pos o u 0) := by
  refine fixed (fun z => σ (pos o u z)) i fun w p t => ?_
  rw [vertical h b k p (by omega)]
  simp

lemma east_color (h : Labels o n Λ F (hor (pos o r₁ 0)) (hor (pos o r₀ (n+1))) σ)
    (b : cube o (n+1) ⊆ Λ) (p : 0 ≤ r₁) (q : r₁ ≤ n)
    (i : 0 ≤ u) (j : u ≤ n+1) :
    σ (pos o (n+1) u) ≠ σ (pos o 0 0) := by
  rw [vertical_fixed h b (.inr rfl) i j]
  refine changes (fun z => σ (pos o z 0)) p (by omega : r₁ < n+1) fun w k t => ?_
  rw [horizontal h b (.inl rfl) k t]
  simp [show (0:ℤ) ≠ n+1 by omega]

lemma north_color (h : Labels o n Λ F (ver (pos o 0 r₂)) (hor (pos o r₀ (n+1))) σ)
    (b : cube o (n+1) ⊆ Λ) (a : (n:ℤ) ≤ 2*r₀) (p : 0 ≤ r₂) (q : r₂ ≤ n)
    (i : 0 ≤ u) (j : 2*u ≤ n+1) :
    σ (pos o u (n+1)) ≠ σ (pos o 0 0) := by
  rw [top_fixed h b a (fun j => hor_ne_ver _ _) i j]
  refine changes (fun z => σ (pos o 0 z)) p (by omega : r₂ < n+1) fun w k t => ?_
  rw [vertical h b (.inl rfl) k t]
  simp

lemma west_color (h : Labels o n Λ F (ver (pos o 0 r₂)) (hor (pos o r₀ (n+1))) σ)
    (b : cube o (n+1) ⊆ Λ) (a : (n:ℤ) ≤ 2*r₂)
    (i : 0 ≤ u) (j : 2*u ≤ n+1) :
    σ (pos o 0 u) = σ (pos o 0 0) := by
  refine fixed (fun z => σ (pos o 0 z)) i fun w k t => ?_
  rw [vertical h b (.inl rfl) k (by omega)]
  simp [show w ≠ r₂ by omega]

end Planar
end Magnets
