import Gibbs.Rows.Mass

/-! # An exact integral over all frequencies and its symmetric truncation -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

def cut (D : Energy μ) (P : Op μ) (T : ℝ) :=
  ((norming⁻¹:ℝ):ℂ) • ∫ u in Set.Icc (-T) T, band D P u

lemma band_finite (D : Energy μ) (P : Op μ) : Integrable (band D P) := by
  unfold band
  exact integrable_finset_sum _ fun i _ =>
    ((bare_finite (D.freq i)).ofReal (𝕜 := ℂ)).smul_const _

lemma band_on (D : Energy μ) (P : Op μ) (E : Set ℝ) :
    (∫ u in E, band D P u) =
      ∑ i, ((∫ u in E, bare u (D.freq i):ℝ):ℂ) • D.piece i P := by
  have k (i : μ × μ) := ((bare_finite (D.freq i)).ofReal (𝕜 := ℂ)).smul_const (D.piece i P)
  unfold band
  erw [integral_finset_sum _ (fun i _ => (k i).integrableOn)]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_smul_const,integral_ofReal]
  rfl

lemma band_total (D : Energy μ) (P : Op μ) :
    ((norming⁻¹:ℝ):ℂ) • ∫ u, band D P u = P := by
  rw [←setIntegral_univ,band_on]
  simp only [setIntegral_univ,bare_mass,←Finset.smul_sum,Energy.pieces,smul_smul,
    ←Complex.ofReal_mul,inv_mul_cancel₀ norming_pos.ne',Complex.ofReal_one,one_smul]

lemma cut_diff (D : Energy μ) (P : Op μ) (T : ℝ) :
    P-cut D P T = ((norming⁻¹:ℝ):ℂ) • ∫ u in (Set.Icc (-T) T)ᶜ, band D P u := by
  rw [setIntegral_compl measurableSet_Icc (band_finite _ _),smul_sub,band_total]
  rfl

lemma bare_even (T ν : ℝ) :
    (∫ u in Set.Icc (-T) T, bare u (-ν)) = ∫ u in Set.Icc (-T) T, bare u ν := by
  rw [←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc,
    ←integral_neg_eq_self _ volume]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have w : -v ∈ Set.Icc (-T) T ↔ v ∈ Set.Icc (-T) T := by
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  dsimp only
  simp only [Set.indicator_apply,w,bare,show -v - -ν = -(v-ν) by ring,neg_sq]

lemma cut_star (D : Energy μ) (p : P.IsHermitian) (T : ℝ) :
    (cut D P T).IsHermitian := by
  rw [Matrix.IsHermitian,cut,band_on,conjTranspose_smul,conjTranspose_sum,
    show star ((norming⁻¹:ℝ):ℂ) = ((norming⁻¹:ℝ):ℂ) from Complex.conj_ofReal _]
  congr 1
  rw [← (Equiv.prodComm μ μ).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Equiv.prodComm_apply,swap_freq,swap_piece D p,conjTranspose_conjTranspose,bare_even]

end Rows
end Gibbs
