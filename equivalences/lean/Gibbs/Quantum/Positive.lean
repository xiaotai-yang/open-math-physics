import Gibbs.Quantum.Flow

/-!
# Positivity of a semigroup from positive approximants

A scalar shift of the generator only rescales its exponential by a positive
number. A norm limit of such shifted examples suffices. This avoids use of
a product formula.
-/
noncomputable section
open Matrix NormedSpace Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
namespace Gibbs

section Banach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

lemma evolution_shift (L : X →L[ℂ] X) (t s : ℝ) (x : X) :
    evolution ((s : ℂ) • (1 : X →L[ℂ] X) + L) t x =
      (Real.exp (t*s) : ℂ) • evolution L t x := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
  unfold evolution
  rw [smul_add, smul_smul, NormedSpace.exp_add_of_commute
    ((Commute.one_left _).smul_left _), ContinuousLinearMap.mul_apply, Complex.ofReal_exp,
    Complex.ofReal_mul]
  exact exp_eigen (by simp)

lemma evolution_continuous (L K : X →L[ℂ] X) (t : ℝ) (x : X) :
    Continuous fun s : ℝ => evolution (L + (s : ℂ) • K) t x := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
  apply Continuous.clm_apply _ continuous_const
  exact NormedSpace.exp_continuous.comp (continuous_const.smul
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)))

end Banach

variable {ι : Type*} [Fintype ι]

lemma psd_limit {I : Type*} {l : Filter I} [l.NeBot] {A : I → Op ι} {B : Op ι}
    (h : Tendsto A l (𝓝 B)) (hp : ∀ᶠ i in l, (A i).PosSemidef) : B.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · have k : IsClosed {X : Op ι | Xᴴ = X} :=
      isClosed_eq continuous_id'.matrix_conjTranspose continuous_id'
    exact k.mem_of_tendsto h (hp.mono fun _ hi => hi.isHermitian)
  intro x
  have k : Continuous fun X : Op ι => star x ⬝ᵥ X *ᵥ x :=
    continuous_const.dotProduct (continuous_id'.matrix_mulVec continuous_const)
  exact ge_of_tendsto ((k.tendsto B).comp h) (hp.mono fun _ hi => hi.dotProduct_mulVec_nonneg x)

omit [Fintype ι] in
lemma psd_real_smul {t : ℝ} (ht : 0 ≤ t) {A : Op ι} (h : A.PosSemidef) :
    ((t : ℂ) • A).PosSemidef := h.smul (Complex.nonneg_iff.mpr ⟨ht, rfl⟩)

variable [DecidableEq ι]

def Positive (L : Generator ι) : Prop := ∀ A, A.PosSemidef → (L A).PosSemidef

variable {L : Generator ι}

lemma Positive.pow (hp : Positive L) (n : ℕ) : Positive (L^n) := by
  intro A hA
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact hp _ ih

lemma Positive.smul (hp : Positive L) {t : ℝ} (ht : 0 ≤ t) : Positive ((t : ℂ) • L) :=
  fun A hA => psd_real_smul ht (hp A hA)

lemma Positive.flow (hp : Positive L) {t : ℝ} (ht : 0 ≤ t) : Positive (flow L t) := by
  intro A hA
  apply psd_limit (exp_apply_hasSum ((t : ℂ) • L) A).tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  rw [← Matrix.nonneg_iff_posSemidef]
  refine Finset.sum_nonneg fun k _ => ?_
  have q := (hp.smul ht).pow k A hA
  have kn : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := by positivity
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using (psd_real_smul kn q).nonneg

lemma positive_of_shift {s : ℝ} (h : Positive ((s : ℂ) • (1 : Generator ι) + L))
    {t : ℝ} (ht : 0 ≤ t) : Positive (flow L t) := by
  intro A hA
  have k := h.flow ht A hA
  rw [flow, evolution_shift] at k
  have p := psd_real_smul (inv_nonneg.mpr (Real.exp_pos (t*s)).le) k
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_pos _).ne',
    Complex.ofReal_one, one_smul] at p
  exact p

theorem positive_of_approx (K : Generator ι)
    (h : ∀ s : ℝ, 0 < s → Positive ((↑(s⁻¹) : ℂ) • (1 : Generator ι) +
      (L + (s : ℂ) • K))) {t : ℝ} (ht : 0 ≤ t) : Positive (flow L t) := by
  intro A hA
  have lim := (evolution_continuous L K t A).continuousAt (x := 0)
  have k : Tendsto (fun s : ℝ => flow (L + (s : ℂ) • K) t A) (𝓝[>] 0)
      (𝓝 (flow L t A)) := by
    simpa only [flow, Complex.ofReal_zero, zero_smul, add_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) lim.tendsto)
  apply psd_limit k
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact positive_of_shift (h s hs) ht A hA

end Gibbs
