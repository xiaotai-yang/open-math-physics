import Gibbs.FirstOrder.Product

/-! # A single scalar estimate to sum the localized expansion -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}

def error (D : Op ν) (P Q : Matrix ν ξ ℂ) (E : Op ν) :=
  matHsNorm (E*P) + matHsNorm (dev D P Q E)

def charge (D V : Op ν) := ‖V‖ + Axes.size D V

lemma product_le (D : Op ν) (P Q : Matrix ν ξ ℂ) (E V : Op ν) :
    matHsNorm (dev D P Q (V*E)) ≤ charge D V * error D P Q E := by
  apply (product D P Q E V).trans
  rw [charge,error]
  have u : 0 ≤ Axes.size D V := norm_nonneg _
  linarith [mul_nonneg (norm_nonneg V) (matHsNorm_nonneg (E*P)),
    mul_nonneg u (matHsNorm_nonneg (dev D P Q E))]

lemma scale (x y z : Site d) (q : ℕ) :
    w (q+step d) z y * width x y^q ≤ width x z^q * w (step d) z y := by
  rw [Weight.w,pow_add,mul_inv,Weight.w]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Weight.pos _ _).le
    (Weight.mult x z y) q) (mul_nonneg (inv_nonneg.mpr (pow_pos (Weight.pos _ _) _).le)
      (inv_nonneg.mpr (pow_pos (Weight.pos _ _) _).le))).trans_eq
  rw [mul_pow]
  have u := (pow_pos (Weight.pos z y) q).ne'
  field_simp

lemma local_term (x y z : Site d) (p q : ℕ)
    (h : charge D V ≤ a * width x z^p * w (q+step d) z y)
    (j : error D P Q E ≤ b * width x y^q)
    (k : 0 ≤ a) (l : 0 ≤ b) :
    matHsNorm (dev D P Q (V*E)) ≤
      a*b * width x z^(p+q) * w (step d) z y := by
  have c : 0 ≤ charge D V := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have n : 0 ≤ error D P Q E := add_nonneg (matHsNorm_nonneg _) (matHsNorm_nonneg _)
  apply ((product_le _ _ _ _ _).trans (mul_le_mul h j n (c.trans h))).trans
  have u := mul_le_mul_of_nonneg_left (scale x y z q)
    (mul_nonneg (mul_nonneg k l) (pow_pos (Weight.pos x z) p).le)
  rw [pow_add (width x z)]
  linarith

end Gibbs.FirstOrder
