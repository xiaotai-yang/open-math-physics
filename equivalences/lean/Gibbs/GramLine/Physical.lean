import Gibbs.GramLine.Outside
import Gibbs.GramLine.Uniform
import Gibbs.Direct.Upper
import Gibbs.Direct.Vector

/-! # The cost of the actual jumps controls the parent in operator order -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
open Parent Rotation Direct Double Purity Alignment Register
variable [DecidableEq μ] {D : Energy μ} {P X : Op μ} {r T C c b : ℝ}
  {ρ : State (μ × μ)}


def jumpGram (D : Energy μ) (P : Op μ) := bulk D.freq (channel D P) 0

lemma positive (D : Energy μ) (P : Op μ) : (jumpGram D P).PosSemidef :=
  bulk_psd _ _ _

lemma integral (D : Energy μ) (P : Op μ) (v : Recovery.VectorState (idOp μ) (idOp μ) X ρ) :
    wt ρ (jumpGram D P) =
      ∫ u, matHsNorm (Regularization.row D (jump D P u) X)^2 := by
  rw [wt,jumpGram,bulk_mean D P v]
  simp_rw [jump_cost]
  rfl

def offset (r T : ℝ) := rate * (ceiling r * exp (-T))
def multiplierAt (T : ℝ) := rate * price T

lemma offset_nonneg (r T : ℝ) : 0 ≤ offset r T :=
  mul_nonneg rate_nonneg (mul_nonneg (ceiling_nonneg _) (exp_pos _).le)

lemma multiplierAt_nonneg (T : ℝ) : 0 ≤ multiplierAt T :=
  mul_nonneg rate_nonneg (price_pos _).le

theorem operator (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (T : ℝ) :
    Cap (Parent.seed D P - (multiplierAt T:ℂ) • jumpGram D P) (offset r T) := by
  apply Direct.cap
  · rw [Matrix.IsHermitian,conjTranspose_sub,(seed_psd _ _).isHermitian.eq,conjTranspose_smul,
      (positive _ _).isHermitian.eq,show star (multiplierAt T:ℂ) = (multiplierAt T:ℂ) from Complex.conj_ofReal _]
  intro ρ y
  obtain ⟨X,_,v⟩ := pure_amplitude y
  have l := compare _ _ (bounded a p h v) T
  rw [wt,State.mean_diff,Complex.sub_re,State.mean_smul,real_part,
    seed_mean _ _ v,jumpGram,bulk_mean D P v,sub_le_iff_le_add,offset,multiplierAt,
    mul_assoc rate (price _),←mul_add]
  exact l

end Gibbs.GramLine
