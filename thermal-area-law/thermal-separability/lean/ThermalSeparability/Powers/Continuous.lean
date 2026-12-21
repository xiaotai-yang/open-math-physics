import ThermalSeparability.Powers.Bounds

/-! Joint continuity for positive matrices, including a weight that
vanishes. At zero the spectral bound costs t log(dim) and tends to zero.
No choice of eigenvectors is differentiated. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

variable {A : Type} [Fintype A] [DecidableEq A]
  {I : Type} {l : Filter I} {u : I → ℝ} {t : ℝ} {Y : I → Op A} {X : Op A}

theorem limit_lg (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef) :
    Tendsto (fun i => lg (Y i)) l (𝓝 (lg X)) :=
  (lg_cont X h).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hy,hp⟩)

theorem limit_inv (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i => (Y i)⁻¹) l (𝓝 X⁻¹) := by
  simp_rw [nonsing_inv_eq_ringInverse]
  exact (differentiableAt_inverse (𝕜 := ℝ) h.isUnit).continuousAt.tendsto.comp hy

theorem limit_pw (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef)
    (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => pw (u i) (Y i)) l (𝓝 (pw t X)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op A)
  exact (NormedSpace.exp_continuous.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp hu).smul (limit_lg h hy hp))

omit [DecidableEq A] in
theorem limit_trace {X : Op A} (hy : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i => (Y i).trace.re) l (𝓝 X.trace.re) :=
  ((Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)).tendsto X).comp hy

theorem limit_mass (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef)
    (hu : Tendsto u l (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => mass (u i) (Y i)) l (𝓝 (mass t X)) :=
  limit_trace (limit_pw h hy hp (hu.inv₀ ht.ne'))

variable [Nonempty A]

theorem limit_density (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef)
    (hu : Tendsto u l (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => density (u i) (Y i)) l (𝓝 (density t X)) :=
  ((Complex.continuous_ofReal.tendsto _).comp
    ((limit_mass h hy hp hu ht).inv₀ (mass_pos h t).ne')).smul
    (limit_pw h hy hp (hu.inv₀ ht.ne'))

theorem limit_fee_pos (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef)
    (hu : Tendsto u l (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => fee (u i) (Y i)) l (𝓝 (fee t X)) := by
  rw [fee,if_pos ht]
  apply (hu.mul ((limit_mass h hy hp hu ht).log (mass_pos h t).ne')).congr'
  filter_upwards [hu.eventually (lt_mem_nhds ht)] with i hi
  exact (if_pos hi).symm

theorem limit_fee (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef)
    (hu : Tendsto u l (𝓝 t)) (ht : 0 ≤ t) (hn : ∀ᶠ i in l, 0 ≤ u i) :
    Tendsto (fun i => fee (u i) (Y i)) l (𝓝 (fee t X)) := by
  rcases ht.eq_or_lt with rfl|ht
  · have hl := hy.norm.log (pd_norm h).ne'
    have hs := hl.add (hu.mul_const (log (Fintype.card A)))
    rw [zero_mul,add_zero] at hs
    rw [fee_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hs
      (hp.mono fun _ e => fee_lower e _) ((hp.and hn).mono fun _ he => fee_upper he.1 he.2)
  exact limit_fee_pos h hy hp hu ht

/-- At t=0 and positive t in a single expression. -/
def entropyRate (t : ℝ) (X : Op A) :=
  (fee t X - (trace (density t X * lg X)).re) / t

theorem entropyRate_eq (h : X.PosDef) (ht : 0 < t) :
    entropyRate t X = S (soft h t) := by
  rw [entropyRate,soft_objective h ht,←soft_mat h,State.mean]
  field_simp
  ring

theorem limit_entropyRate (h : X.PosDef) (hy : Tendsto Y l (𝓝 X)) (hp : ∀ᶠ i in l, (Y i).PosDef)
    (hu : Tendsto u l (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => entropyRate (u i) (Y i)) l (𝓝 (entropyRate t X)) :=
  ((limit_fee_pos h hy hp hu ht).sub
    (limit_trace ((limit_density h hy hp hu ht).mul (limit_lg h hy hp)))).div hu ht.ne'

end ThermalSeparability.Powers
