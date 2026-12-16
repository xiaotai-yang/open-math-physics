import Gibbs.LocalError.Uniform

/-! # Move a coefficient through a logarithmic level -/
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

def dev (D : Op ν) (P Q : Matrix ν ξ ℂ) (E : Op ν) := E*Q - D*(E*P)

omit [DecidableEq ν] [DecidableEq ξ] [Fintype ξ] in
lemma split (D : Op ν) (P Q : Matrix ν ξ ℂ) (E V : Op ν) :
    dev D P Q (V*E) = V*dev D P Q E - (D*V-V*D)*(E*P) := by
  simp only [dev,Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul]
  abel

lemma product (D : Op ν) (P Q : Matrix ν ξ ℂ) (E V : Op ν) :
    matHsNorm (dev D P Q (V*E)) ≤
      ‖V‖ * matHsNorm (dev D P Q E) + Axes.size D V * matHsNorm (E*P) := by
  rw [split]
  exact (Ordered.hs_sub _ _).trans (add_le_add
    (matHsNorm_mul_le_opNorm_mul_hsNorm _ _) (matHsNorm_mul_le_opNorm_mul_hsNorm _ _))

omit [DecidableEq ν] [DecidableEq ξ] in
lemma sum_le {α : Type} (D : Op ν) (P Q : Matrix ν ξ ℂ) (a : α → Op ν) (s : Finset α) :
    matHsNorm (dev D P Q (∑ i ∈ s, a i)) ≤
      ∑ i ∈ s, matHsNorm (dev D P Q (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dev,matHsNorm,matHsNormSq_eq_sum]
  | @insert i s h k =>
    rw [sum_insert h,sum_insert h]
    have e (A B : Op ν) : dev D P Q (A+B) = dev D P Q A + dev D P Q B := by
      rw [dev,dev,dev,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add]
      abel
    rw [e]
    exact (Ordered.hs_add _ _).trans (add_le_add le_rfl k)

end Gibbs.FirstOrder
