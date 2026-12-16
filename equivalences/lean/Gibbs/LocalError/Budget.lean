import Gibbs.LocalError.Shape

/-! # Reserve one summable power for comparing different centers -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalError
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {Y Z : Matrix μ κ ℂ} {M : Op μ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}

open FilteredList

omit [Fintype ι] [DecidableEq ι] in
lemma product (x : Site d) (K : ℝ) (j : ↥Λ × ι) (a : ℝ) (p q : ℕ) :
    coeff x (q+p) K j * (Weight.width x j.1.val ^ q * a)^2 =
      coeff x p K j * a^2 := by
  rw [coeff_eq,coeff_eq,pow_add]
  have k := (pow_pos (Weight.pos x j.1.val) q).ne'
  have r (z y : ℝ) : z*(Weight.width x j.1.val ^ q*y) =
      z*y*Weight.width x j.1.val ^ q := by ring
  rw [r K,mul_pow,mul_inv,mul_pow (Weight.width x j.1.val ^ q),mul_assoc,
    ←mul_assoc ((_ ^ q)^2)⁻¹,inv_mul_cancel₀ (pow_ne_zero 2 k),one_mul]

def cap (B : Binning.Bins r δ) (d : ℕ) (T : ℝ) :=
  ((FilteredList.amplitude B d T)^2)⁻¹ * (Fintype.card (Index B)*budget d)

lemma cap_nn (B : Binning.Bins r δ) (d : ℕ) (T : ℝ) : 0 ≤ cap B d T := by
  have k := Weight.budget_pos d
  unfold cap
  positivity

lemma weighted {E : ↥H.sites × Index B → ℝ} (s : Shape q b₀)
    (t : step d ≤ p+p) (k : 0 ≤ C) (u : ∀ i, 0 ≤ E i) (v : ∀ i, E i ≤ C*b₀ i.1.val)
    (T : ℝ) (x : Site d) :
    ∑ i, weights B T H x (q+p) i * E i^2 ≤ cap B d T * (C*b₀ x)^2 := by
  let K := FilteredList.amplitude B d T
  have g := FilteredList.total H.sites (Index B) x t K
  apply le_trans _ (mul_le_mul_of_nonneg_right g (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have e : E i ≤ Weight.width x i.1.val ^ q * (C*b₀ x) :=
    (v i).trans ((mul_le_mul_of_nonneg_left (s.near x _) k).trans_eq (mul_left_comm _ _ _))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u i) e 2)
    (coeff_pos (amplitude_pos B d T) x _ i).le).trans_eq (product x K i _ p q)

end Gibbs.LocalError
