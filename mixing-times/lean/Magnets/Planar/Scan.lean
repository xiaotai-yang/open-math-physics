import Magnets.Planar.Portals

/-! # Reading the coloring along a side of the square -/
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

variable {l : Edge 2}

lemma unchanged {a b : Bool} : (a ^^ b) = false ↔ b = a := by
  cases a <;> cases b <;> decide

lemma fixed (f : ℤ → Bool) {a b : ℤ} (p : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → (f i ^^ f (i+1)) = false) : f b = f a := by
  induction b,p using Int.le_induction with
  | base => rfl
  | succ b q ih =>
    exact (unchanged.mp (h _ q (by omega))).trans (ih fun i u v => h i u (by omega))

lemma changes (f : ℤ → Bool) {b i : ℤ} (p : 0 ≤ i) (q : i < b)
    (h : ∀ j, 0 ≤ j → j < b → (f j ^^ f (j+1)) = decide (j=i)) :
    f b ≠ f 0 := by
  have a := fixed f p (fun j u v => by rw [h j u (by omega),decide_eq_false v.ne])
  have y := fixed f (show i+1 ≤ b by omega)
    (fun j u v => by rw [h j (by omega) v,decide_eq_false (by omega : j ≠ i)])
  rw [y,←a]
  intro t
  have w := h i p q
  simp [t] at w

lemma horizontal (h : Labels o n Λ F e l σ) (b : cube o (n+1) ⊆ Λ)
    (i : v = 0 ∨ v = n+1) (r : 0 ≤ u) (t : u < n+1) :
    (σ (pos o u v) ^^ σ (pos o (u+1) v)) =
    (decide (hor (pos o u v) = e) ^^ decide (hor (pos o u v) = l)) := by
  have a : Rim o (n+1) (hor (pos o u v)) := by
    simp [Rim,xy_cube,hor,right]; omega
  have y := h.rim _ (mem_axial.mpr ⟨⟨b a.1,b a.2.1⟩,0,rfl⟩) a
  change (σ (pos o u v) ^^ σ (step (pos o u v) 0)) = _ at y
  rw [right] at y
  exact y

lemma vertical (h : Labels o n Λ F e l σ) (b : cube o (n+1) ⊆ Λ)
    (i : u = 0 ∨ u = n+1) (r : 0 ≤ v) (t : v < n+1) :
    (σ (pos o u v) ^^ σ (pos o u (v+1))) =
    (decide (ver (pos o u v) = e) ^^ decide (ver (pos o u v) = l)) := by
  have a : Rim o (n+1) (ver (pos o u v)) := by
    simp [Rim,xy_cube,ver,up]; omega
  have y := h.rim _ (mem_axial.mpr ⟨⟨b a.1,b a.2.1⟩,1,rfl⟩) a
  change (σ (pos o u v) ^^ σ (step (pos o u v) 1)) = _ at y
  rw [up] at y
  exact y

end Planar
end Magnets
