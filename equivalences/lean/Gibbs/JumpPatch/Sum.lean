import Gibbs.GramLine.Physical

/-! # Linear combinations of local operator inequalities -/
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


omit [Fintype ι] [Fintype μ] in
lemma sum_cap (L W : ι → Op μ) (I : Finset ι)
    (h : ∀ i ∈ I, Cap (L i - (b:ℂ) • W i) C) :
    Cap ((∑ i ∈ I, L i) - (b:ℂ) • (∑ i ∈ I, W i)) (I.card * C) := by
  have l : (∑ i ∈ I, ((C:ℂ) • (1:Op μ) - (L i - (b:ℂ) • W i))).PosSemidef := by
    rw [←Matrix.nonneg_iff_posSemidef]
    exact sum_nonneg fun i v => PosSemidef.nonneg (h i v)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,←Finset.smul_sum,
    ←Nat.cast_smul_eq_nsmul ℂ,smul_smul] at l
  simpa only [Cap,Complex.ofReal_mul,Complex.ofReal_natCast] using l

omit [Fintype μ] in
lemma raise {A : Op μ} (h : Cap A b) (p : b ≤ C) : Cap A C := by
  have k := (PosSemidef.one (n:=μ) (R:=ℂ)).smul
    (show 0 ≤ ((C-b:ℝ):ℂ) from Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr p,rfl⟩)
  have v := k.add h
  rwa [Complex.ofReal_sub,sub_smul,←add_sub_assoc,sub_add_cancel] at v

end Gibbs.JumpPatch
