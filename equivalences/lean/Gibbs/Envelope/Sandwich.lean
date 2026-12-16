import Gibbs.Envelope.Terms

/-! # The correction pays for both hypotheses in each logarithmic commutator bound -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

lemma paid (k : ∀ i, 0 ≤ w i) (u : load C w ≤ 1/2)
    (j : w i = (a^2)⁻¹) (p : 0 < a) : ‖C i‖ ≤ a := by
  have v : w i * ‖C i‖^2 ≤ 1 := (single_le_sum (f := fun z => w z * ‖C z‖^2)
    (fun z _ => mul_nonneg (k z) (sq_nonneg _)) (mem_univ i)).trans
      (u.trans (by norm_num))
  rw [j, inv_mul_le_iff₀ (sq_pos_of_pos p),mul_one] at v
  exact le_of_sq_le_sq v p.le

omit [DecidableEq μ] in
lemma transfer (h : (b:ℂ) • X ≤ Z) (j : b = (a^2)⁻¹) (p : 0 < a) :
    X ≤ ((a^2:ℝ):ℂ) • Z := by
  have h₁ := positive (sq_nonneg a) h
  rw [smul_smul,j,←Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one,one_smul] at h₁
  exact h₁

omit [DecidableEq κ] in
lemma Adjust.safe (h : Adjust C D w Y B G) (k : ∀ i, 0 ≤ w i) (u : load C w ≤ 1/2)
    (j : w i = (a^2)⁻¹) (p : 0 < a) (e : (C i).IsHermitian) :
    Trim.Safe (Y*Yᴴ+G) (C i) a := by
  have l := transfer (h.test k i) j p
  rw [e.eq] at l
  exact ⟨l,paid k u j p⟩

omit [DecidableEq κ] in
lemma Adjust.letter (h : Adjust C D w Y B G) (k : ∀ i, 0 ≤ w i)
    (j : w i = (a^2)⁻¹) (p : 0 < a) :
    dif C D Y i * (dif C D Y i)ᴴ ≤ ((a^2:ℝ):ℂ) • (Y*Yᴴ+G) := transfer (h.res k i) j p

end Gibbs.Envelope
