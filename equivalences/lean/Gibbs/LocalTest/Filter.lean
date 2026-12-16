import Gibbs.LocalTest.Maximum

/-! # A local spectral projection with a bounded inverse on its complement -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}

lemma fn_sub (h : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn h f - hermFn h g = hermFn h (fun x => f x - g x) := by
  unfold hermFn
  rw [←Matrix.sub_mul,←Matrix.mul_sub]
  congr 2
  ext i j : 1
  simp only [sub_apply,diagonal_apply]
  split <;> simp

lemma fn_bound (h : A.IsHermitian) {f : ℝ → ℝ} (g : 0 ≤ b) (p : ∀ x, |f x| ≤ b) :
    ‖hermFn h f‖ ≤ b := by
  change CkgGap.opNorm _ ≤ _
  rw [hermFn_opNorm,pi_norm_le_iff_of_nonneg g]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact p _

def low (a x : ℝ) := if |x| ≤ a then (1:ℝ) else 0
def high (a x : ℝ) := if |x| ≤ a then (0:ℝ) else x⁻¹

lemma spectral (h : A.IsHermitian) (p : 0 < a) :
    ∃ P B : Op μ, Projection P ∧ ‖P*A*P‖ ≤ a ∧ ‖B‖ ≤ a⁻¹ ∧
      1-P = B*A ∧ 1-P = A*B := by
  refine ⟨hermFn h (low a),hermFn h (high a),⟨hermFn_isHermitian _ _,?_⟩,?_,?_,?_,?_⟩
  · rw [hermFn_mul]
    congr 1
    funext x
    unfold low
    split <;> simp
  · have e : hermFn h (low a) * A * hermFn h (low a) =
        hermFn h (fun x => low a x * id x * low a x) := by
      rw [←hermFn_mul,←hermFn_mul,hermFn_eq_spectral]
    rw [e]
    apply fn_bound h p.le
    intro x
    unfold low
    split <;> simp_all only [id_eq,one_mul,mul_one,zero_mul,abs_zero,le_of_lt p]
  · apply fn_bound h (by positivity)
    intro x
    unfold high
    split
    · rw [abs_zero]; positivity
    · next n =>
      rw [abs_inv]
      exact (inv_le_inv₀ (lt_of_lt_of_le p (le_of_not_ge n)) p).mpr (le_of_not_ge n)
  · rw [←hermFn_one h,fn_sub]
    calc
      _ = hermFn h (fun x => high a x * id x) := by
        congr 1
        funext x
        unfold low high
        split
        · simp
        · next k =>
          have q : x ≠ 0 := by intro e; rw [e,abs_zero] at k; exact k p.le
          simp [q]
      _ = _ := by rw [←hermFn_mul,hermFn_eq_spectral]
  · rw [←hermFn_one h,fn_sub]
    calc
      _ = hermFn h (fun x => id x * high a x) := by
        congr 1
        funext x
        unfold low high
        split
        · simp
        · next k =>
          have q : x ≠ 0 := by intro e; rw [e,abs_zero] at k; exact k p.le
          simp [q]
      _ = _ := by rw [←hermFn_mul,hermFn_eq_spectral]

end Gibbs.LocalTest
