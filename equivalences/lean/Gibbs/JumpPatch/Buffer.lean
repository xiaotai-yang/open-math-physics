import Gibbs.JumpPatch.Local
import Gibbs.Direct.Data

/-! # Local approximation to one physical jump Gram near the patch -/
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


def patch (H : Sample d) (x : Site d) (s : ℕ) := actual H.energy (boxAt H.sites x s)

lemma locate (l : Movement d R J U) (y : 0 < U) (j : 0 ≤ J)
    (h : RangeOn M.sites M.D R) (g : Incident M.sites M.D J)
    (x : M.sites) (v : x.val ∈ I) (p : 4*R ≤ n) :
    ∃ A : Op (Bits M.sites × Bits M.sites), Local (Layout.data d)
      (hood_sub : hood M.sites I n ⊆ M.sites) A ∧
      ‖A-site M.energy x‖ ≤
        siteSize d R J * U * exp (-(radiusRate d R J/2)*n) := by
  obtain ⟨m,e⟩ : ∃ m, n = m+R+R := ⟨n-2*R,by omega⟩
  subst n
  let S := hood M.sites I (m+R+R)
  have i : S ⊆ M.sites := hood_sub
  have p₁ : x.val ∈ S := mem_hood.mpr ⟨x.property,x.val,v,near_self _ _⟩
  let z : S := ⟨x.val,p₁⟩
  refine ⟨sites i (site (M.piece i) z),⟨_,rfl⟩,
    (site_close l y j h g i z (seed_cover x v _)).trans ?_⟩
  have k : ((m+R+R:ℕ):ℝ) ≤ 2*m := by exact_mod_cast (show m+R+R ≤ 2*m by omega)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left k (radiusRate_pos d R J).le]))
      (mul_nonneg (siteSize_nonneg _ _ _) y.le)

end Gibbs.JumpPatch
