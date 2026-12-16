import Gibbs.Skew.Turn

/-! # The shape required of the two first-order bounds -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Rotation Nearest Detector
variable {d n p q k s r : ℕ} {Λ I : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L R W : Op (D.V Λ)}
  {a b c C δ ε u m : ℝ} {G : Layout d}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ]
  {P Q : Matrix μ κ ℂ} {M : Op μ} {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {i : Λ}

def Bound (D : Layout d) {Λ : Region d} (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (R : Op (D.V Λ)) (M : Op μ) (P Q : Matrix μ κ ℂ)
    (x : Site d) (p q : ℕ) (b : ℝ) :=
  ∀ (y : Λ) {a : ℝ} {Z : Op (D.V Λ)}, Tiny D y.val p a Z → Z*R = 0 →
    error M P Q (f Z) ≤ a * width x y.val ^ q * b

def fee (d p q : ℕ) (a c : ℝ) :=
  factorCost p (q+step d) a * 3^q * c^2

lemma fee_nn (d p q : ℕ) (h : 0 ≤ a) (c : ℝ) : 0 ≤ fee d p q a c := by
  have := Nearest.factor_pos (p+(q+step d))
  unfold fee factorCost
  positivity

omit [DecidableEq μ] in
lemma error_nn (M : Op μ) (P Q : Matrix μ κ ℂ) (L : Op μ) :
    0 ≤ error M P Q L := add_nonneg (matHsNorm_nonneg _) (matHsNorm_nonneg _)

lemma term (g : Bound D f R M P Q i.val p q b)
    (y : Λ) (h : Tiny D i.val p (factorCost p (q+step d) a * w (q+step d) i.val y.val * c) A)
    (n : A*R=0) (l : Tiny D y.val p (1*c) B) (m : B*R=0) :
    error M P Q (f A)*error M P Q (f B) ≤
      fee d p q a c * b^2 * w (step d) i.val y.val := by
  apply (mul_le_mul (g i h n) (g y l m) (error_nn _ _ _ _)
    ((error_nn _ _ _ _).trans (g i h n))).trans_eq
  have e : width i.val i.val = 3 := by simp [width,Weight.same]
  rw [e,fee,←Weight.cancel q (step d)]
  ring

end Gibbs.Skew
