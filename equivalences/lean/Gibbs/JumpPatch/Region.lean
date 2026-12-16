import Gibbs.JumpPatch.Sum

/-! # The unshifted Gram matrix on a finite patch -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.JumpPatch
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
open Parent Rotation Direct Double Purity Alignment Register
variable [DecidableEq μ] {D : Energy μ} {P X : Op μ} {r T C c b : ℝ}
  {ρ : State (μ × μ)}
open GramLine
variable {d R n m s k : ℕ} {J U : ℝ} {Λ I S : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x : Site d}


def site (G : Energy (Bits Λ)) (x : Λ) := ∑ a : Axis, jumpGram G (onsite Λ (x,a))

def actual (G : Energy (Bits Λ)) (I : Region d) := ∑ x ∈ terms Λ I, site G x

lemma psd (G : Energy (Bits Λ)) (I : Region d) : (actual G I).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef,actual]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (GramLine.positive _ _).nonneg

lemma site_cap (h : G.mat = Gibbs.total Λ V) (k : RangeOn Λ V R)
    (g : Incident Λ V J) (j : 0 ≤ J) (x : Λ) (T : ℝ) :
    Cap (termAt G x - (multiplierAt T:ℂ) • site G x) (3*offset (width d R J) T) := by
  have v (a : Axis) := GramLine.operator (seed_decay h k g j (x,a)) (width_pos d R j)
    (onsite_hermitian _ _) T
  simpa only [termAt,site,Axis,card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    sum_cap (fun a => Parent.seed G (onsite Λ (x,a))) (fun a => jumpGram G (onsite Λ (x,a)))
      univ (fun a _ => v a)

theorem comparison (h : G.mat = Gibbs.total Λ V) (k : RangeOn Λ V R)
    (g : Incident Λ V J) (j : 0 ≤ J) (I : Region d) (T : ℝ) :
    Cap (region G I - (multiplierAt T:ℂ) • actual G I)
      (I.card * (3*offset (width d R J) T)) := by
  rw [region_eq]
  exact raise (sum_cap (termAt G) (site G) (terms Λ I) (fun x _ => site_cap h k g j x T))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (terms_card _ _))
      (mul_nonneg (by norm_num) (offset_nonneg _ _)))

end Gibbs.JumpPatch
