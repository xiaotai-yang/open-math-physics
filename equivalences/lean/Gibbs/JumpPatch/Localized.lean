import Gibbs.JumpPatch.Buffer

/-! # Exponential locality of a physical patch -/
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


open CompactChange

def Localized (M : Sample d) (x : Site d) (s : ℕ) (C c : ℝ) :=
  ∀ n : ℕ, 7*s ≤ n → ∃ A : Op (Block M), Local (Layout.data d)
    (hood_sub : each M.sites (2*n) x ⊆ M.sites) A ∧
    ‖A-patch M x s‖ ≤ ((countAt d s:ℝ)*C)*exp (-c*n)

theorem localized (d R : ℕ) (j : 0 ≤ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (M : Sample d),
      RangeOn M.sites M.D R → Incident M.sites M.D J →
        ∀ (x : Site d) (s : ℕ), 4*R ≤ s → Localized M x s C c := by
  obtain ⟨K,y,l⟩ := movement d R j
  let B := siteSize d R J * K
  have b := mul_nonneg (siteSize_nonneg d R J) y.le
  refine ⟨B+1,radiusRate d R J/2,by unfold B;linarith,half_pos (radiusRate_pos _ _ _),?_⟩
  intro M h g x s p n y₀
  let I := boxAt M.sites x s
  obtain ⟨A,r,k⟩ := approximate_sum (Layout.data d)
    (hood_sub : hood M.sites I n ⊆ M.sites) (terms M.sites I)
    (site M.energy) (mul_nonneg b (exp_nonneg (-(radiusRate d R J/2)*n)))
      (fun z hz => locate l y j h g z (mem_filter.mp hz).2 (by omega))
  refine ⟨A,r.up (box_near y₀ _ _) hood_sub,k.trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr
    ((terms_card _ _).trans (box_card _ _ _))) (le_add_of_nonneg_right zero_le_one)
      b (Nat.cast_nonneg _)) (exp_pos _).le

end Gibbs.JumpPatch
