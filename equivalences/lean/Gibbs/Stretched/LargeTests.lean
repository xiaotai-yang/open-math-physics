import Gibbs.Stretched.Joint

/-! # The same radius improvement works without an aspect bound -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Scale
namespace Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

def BroadAt (F : Family d) (r : ℕ) (η : ℝ) : Prop :=
  ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites),
    InsensitiveAt H I i r (sqrt I.card * η)

lemma BroadAt.relax {t : ℕ} (b : BroadAt F r δ) (h : r ≤ t) (p : δ ≤ ε) :
    BroadAt F t ε := fun H v I i =>
  (b H v I i).relax h (mul_le_mul_of_nonneg_left p (sqrt_nonneg _))

lemma wide (p : 0 ≤ δ) (q : 0 ≤ ε)
    (j : DoubleAt F a 6 s δ) (P : Pack d)
    (u : ∀ H ∈ F, Prepared H P r n ε)
    (h : 6*s + a*s + 6*s ≤ n) (m : r+2*z+r = a*s) (t : 0 < z)
    (y : r+r ≤ M*z) :
    BroadAt F (r+r+6*s) (2 * Scale.bound d M δ ε) := by
  intro H v I i E A
  obtain ⟨W,k,c⟩ := u H v
  have b := checks (G := P.layout) (ξ := readout (zeroData d) P (Λ := H.sites) k.unit)
    v j E hood_sub (double_hood (I := I) (a := r+r) (b := 6*s) le_rfl) c h
  rw [← m] at b
  let w := (zeroData d).pair P.initial
  have f : Accurate (changed H E) (reference H) i (sqrt I.card * (2 * Scale.bound d M δ ε)) :=
    (bilateral (w := w) k i y t (by positivity) p b).relax
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right q) (by norm_num)) (sqrt_nonneg _))
  exact return_physical E f A

lemma wide_step (x : 0 < s) (p : 0 ≤ δ) (q : 0 ≤ ε)
    (j : DoubleAt F (testSize d + 6) 6 (128*s) δ)
    (c : ∀ H ∈ F, Prepared H (memory d (4^d)) (Register.distance d s)
      (big d 0*mesh d s) ε) :
    BroadAt F (zoom d*s) (2 * Scale.bound d (big d 0) δ ε) := by
  have b : DoubleAt F (testSize d) 6 (128*s) δ := by
    intro H v I i n y
    exact j H v I i n fun _ g _ l => (y _ g _ l).mono
      (Nat.mul_le_mul_right _ (by omega))
  rw [zoom_eq]
  apply wide p q b _ c (room d 0 s) (window_eq d s) (mesh_pos x d)
  simpa using enlargement d 0 s

end Iteration
end Gibbs
