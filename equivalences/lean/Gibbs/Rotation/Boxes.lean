import Gibbs.Rotation.Two

/-! # Sparsity at one scale controls every separated-failure term -/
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
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}
variable {G : Layout d} {j : T ⊆ Λ} {a s : ℕ}
  {Ω : Op (D.V Λ × G.V Λ)} {w : Vacuum (D.pair G)}
  {H : Sample d} {F : Family d}

def Sparse (v : Vacuum D) (ρ : State (D.V Λ)) (n : ℕ) (δ : ℝ) :=
  ∀ I : Region d, I ⊆ Λ → Small I n → wt ρ (miss v Λ I) ≤ δ^2

lemma Sparse.at_region (j : Sparse v ρ (M*z) δ) (i : I ⊆ Λ) (k : Small I (M*z)) :
    v.loss ρ i ≤ δ^2 := by rw [← wt_loss];exact j I i k

lemma Sparse.boxes (j : Sparse v ρ ((M+12)*z) δ) (p : Site d) :
    wt ρ (miss v Λ (box Λ z p)) ≤ δ^2 := by
  apply j _ (box_sub.trans wide_sub)
  intro x a y b
  exact (wide_small x (box_sub a) y (box_sub b)).mono (by rw [add_mul];omega)

lemma Sparse.window (j : Sparse v ρ ((M+12)*z) δ) (k : Small I (M*z)) :
    v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ δ^2 := by
  apply j.at_region
  intro x a y b
  exact (small_hood k _ _ x a y b).mono (by rw [add_mul];omega)

def PairData (D : Layout d) {Λ : Region d} (σ : State (D.V Λ)) (z r : ℕ) (ε : ℝ) :=
  ∀ p ∈ Λ.image (index z), ∀ (T : Region d), T ⊆ Λ \ wide Λ z p →
    ∀ h : Disjoint (hood Λ (box Λ z p) r) (hood Λ T r),
      Split σ (D.apart (hood_sub : hood Λ (box Λ z p) r ⊆ Λ) (hood_sub : hood Λ T r ⊆ Λ) h) ε

lemma verify_pairs {σ : State (D.V Λ)} (u : Range (D.pair G) Ω r)
    (j : Sparse w (w.residual u σ) ((M+12)*z) δ)
    (a : PairData D σ z r (ε^2)) (q : 0 ≤ ε) (l : 4*r ≤ z)
    (i : I ⊆ Λ) (k : Small I (M*z)) :
    pairError w (w.residual u σ) z I ((δ^2+ε)^2) := by
  intro p v
  let T := I \ wide Λ z p
  have t : T ⊆ Λ \ wide Λ z p := sdiff_subset_sdiff i (Subset.refl _)
  have y : Apart z (box Λ z p) T :=
    fun _ x _ e b => box_away le_rfl _ (t e) _ x b.symm
  have h := between (Λ := Λ) (r := r) y (by omega)
  have b := between (Λ := Λ) (r := r) (closer (Λ := Λ) (r := r) (s := 2*r) y
    (by omega)) (by omega)
  have m : Small T ((M+12)*z) := fun x e y f =>
    (k x (sdiff_subset e) y (sdiff_subset f)).mono (by rw [add_mul];omega)
  have g := j T (sdiff_subset.trans i) m
  exact (joint u w (box_sub.trans wide_sub) (sdiff_subset.trans i) h b
    (a p (mem_filter.mp v).1 T t h) (j.boxes p) g).trans
      (by nlinarith [mul_nonneg (sq_nonneg δ) q])

end Rotation
end Gibbs
