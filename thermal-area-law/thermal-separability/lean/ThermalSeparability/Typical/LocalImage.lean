import ThermalSeparability.Typical.Shuffle

/-! After the rearrangement the range projection still lives on the
prefix and the spectator. Each extra projection on the input side
therefore buys one supported factor in the variational problem. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable [Nonempty A] (P : Powers.Site B)

def liftRect (P : Powers.Site B) (M : Matrix (A × (A × P.L)) P.L ℂ) :
    Matrix (A × (A × B)) B ℂ :=
  (M ⊗ₖ (1:Op P.R)).submatrix ((P.add A).add A).split.symm P.split.symm

theorem fold_local (M : Op (A × P.L)) :
    fold ((P.add A).inc M) = liftRect P (fold M) := rfl

theorem op_local (M : Matrix (A × (A × P.L)) P.L ℂ) (U : Op (A × (A × P.L))) :
    ((P.add A).add A).inc U * liftRect P M = liftRect P (U*M) := by
  let e : (A × (A × B)) ≃ (A × (A × P.L)) × P.R := ((P.add A).add A).split.symm
  change (U ⊗ₖ (1:Op P.R)).submatrix e e * (M ⊗ₖ (1:Op P.R)).submatrix e P.split.symm = _
  rw [submatrix_mul_equiv,←mul_kronecker_mul,one_mul];rfl

theorem ptr_local (M : Op (A × P.L)) :
    matPtrace1 ((P.add A).inc M) = P.inc (matPtrace1 M) := by
  ext i j : 1
  change (∑ a : A, (P.add A).inc M (a,i) (a,j)) =
    (∑ a : A, M (a,(P.split.symm i).1) (a,(P.split.symm j).1)) *
    (1:Op P.R) (P.split.symm i).2 (P.split.symm j).2
  simp only [P.add_apply,Finset.sum_mul]

variable {P}
theorem keep {M : Op (A × B)} (hm : (P.add A).Contains M) {E : Op P.L}
    (he : Projection E) {k : ℝ} (ht : E.trace.re ≤ exp k)
    (hk : 0 ≤ k) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    Stored (fold (M*sndOp A B (P.inc E))) [fixed ((P.add A).add A) u] (u*(k+1)) := by
  obtain ⟨N,rfl⟩ := hm
  change Op (A × P.L) at N
  let Y : Op (A × P.L) := N * sndOp A P.L E
  have haveE : fold Y * E = fold Y := by
    rw [←fold_right]
    unfold Y
    erw [Matrix.mul_assoc,←map_mul,he.sq]
  obtain ⟨Q,hQ,hQ',hq⟩ := he.support _ haveE
  erw [←P.add_snd,←map_mul]
  change Stored (fold ((P.add A).inc Y)) _ _
  rw [fold_local]
  exact Stored.single (P:=((P.add A).add A)) hQ
    (by erw [op_local,hQ']) (hq.trans ht) hk hu hu'

theorem inc_mono (P : Powers.Site B) {X Y : Op P.L} (h : X ≤ Y) : P.inc X ≤ P.inc Y := by
  rw [Matrix.le_iff,←map_sub]
  exact matReindex_posSemidef _ ((Matrix.le_iff.mp h).kronecker PosSemidef.one)

omit [Nonempty A] [Fintype A] [DecidableEq A] in
theorem scale_mono {X Y : Op A} (h : X ≤ Y) {c : ℝ} (hc : 0 ≤ c) :
    (c:ℂ) • X ≤ (c:ℂ) • Y := by
  rw [Matrix.le_iff,←smul_sub]
  exact (Matrix.le_iff.mp h).smul (Complex.nonneg_iff.mpr ⟨hc,rfl⟩)

omit [Nonempty A] in
theorem reverse_gram {U : Matrix A B ℂ} {c : ℝ} (hc : 0 < c)
    (h : Uᴴ*U ≤ (c:ℂ) • 1) : gram U ≤ (c:ℂ) • 1 := by
  let d := (√c)⁻¹
  have he : (d:ℂ)*d = ((c⁻¹:ℝ):ℂ) := by
    rw [←Complex.ofReal_mul,←sq]
    unfold d
    rw [inv_pow,Real.sq_sqrt hc.le]
  have k : ((d:ℂ) • U)ᴴ * ((d:ℂ) • U) ≤ 1 := by
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,he]
    apply (scale_mono h (inv_nonneg.mpr hc.le)).trans_eq
    rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one,one_smul]
  have g := unit_diagonal k
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,he] at g
  have z := scale_mono g hc.le
  rwa [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hc.ne',Complex.ofReal_one,one_smul] at z

end ThermalSeparability.Typical
