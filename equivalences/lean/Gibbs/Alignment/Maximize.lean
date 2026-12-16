import Gibbs.Alignment.Polar

/-! # Polar optimization with singular data -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
open Filter Topology
variable {f : Op ι →⋆ₐ[ℂ] Op μ} {A W : Op μ}

def unitaries (f : Op ι →⋆ₐ[ℂ] Op μ) :=
  {U | U ∈ Matrix.unitaryGroup μ ℂ ∧ Fixed f U}

lemma compact_unitaries [Nonempty μ] (f : Op ι →⋆ₐ[ℂ] Op μ) :
    IsCompact (unitaries f) := by
  apply (isCompact_closedBall (0 : Op μ) 1).of_isClosed_subset
  · have k : IsClosed {U : Op μ | U ∈ Matrix.unitaryGroup μ ℂ} := by
      simp only [Matrix.mem_unitaryGroup_iff']
      exact isClosed_eq (continuous_star.mul continuous_id) continuous_const
    have t : unitaries f = {U | U ∈ Matrix.unitaryGroup μ ℂ} ∩
          ⋂ X, {U | U * f X = f X * U} := by
      ext U
      simp [unitaries,Fixed,Commute,SemiconjBy]
    rw [t]
    exact k.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
  · intro U h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (opNorm_unitary h.1).le

def attainable (f : Op ι →⋆ₐ[ℂ] Op μ) (W A : Op μ) :=
  ∃ U ∈ Matrix.unitaryGroup μ ℂ, Fixed f U ∧ (trace (W*A)).re ≤ (trace (U*A)).re

lemma attainable_closed [Nonempty μ] (f : Op ι →⋆ₐ[ℂ] Op μ) (W : Op μ) :
    IsClosed {A | attainable f W A} := by
  letI := isCompact_iff_compactSpace.mp (compact_unitaries f)
  let t := (Matrix.traceLinearMap μ ℂ ℂ).toContinuousLinearMap
  let S := {p : Op μ × unitaries f | (t (W*p.1)).re ≤ (t (p.2.val*p.1)).re}
  have p : IsClosed S := isClosed_le
    (Complex.continuous_re.comp (t.continuous.comp (continuous_const.mul continuous_fst)))
    (Complex.continuous_re.comp (t.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)))
  have e : {A | attainable f W A} = Prod.fst '' S := by
    ext A
    constructor
    · rintro ⟨U,u,h,w⟩
      exact ⟨⟨A,⟨U,u,h⟩⟩,w,rfl⟩
    · rintro ⟨⟨B,⟨U,u,h⟩⟩,w,rfl⟩
      exact ⟨U,u,h,w⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ p

lemma invertible_shift (A : Op μ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), IsUnit (A-algebraMap ℂ (Op μ) z) := by
  let t := spectrum ℂ A \ {(0:ℂ)}
  have k : IsClosed t := (Matrix.finite_spectrum A).diff.isClosed
  have b : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ t :=
    nhdsWithin_le_nhds (k.isOpen_compl.mem_nhds (show (0:ℂ) ∉ t from fun u => u.2 rfl))
  filter_upwards [b,self_mem_nhdsWithin] with z h y
  have p : z ∉ spectrum ℂ A := fun s => h ⟨s,y⟩
  simpa using (spectrum.notMem_iff.mp p).neg

theorem Fixed.maximize [Nonempty μ] (h : Fixed f A) (k : ‖W‖ ≤ 1) :
    ∃ U ∈ Matrix.unitaryGroup μ ℂ, Fixed f U ∧ (trace (W*A)).re ≤ (trace (U*A)).re := by
  have q : Tendsto (fun z : ℂ => A - algebraMap ℂ (Op μ) z) (𝓝[≠] 0) (𝓝 A) := by
    have a : Continuous (fun z : ℂ => A - algebraMap ℂ (Op μ) z) :=
      continuous_const.sub (continuous_algebraMap _ _)
    simpa using (a.tendsto (0:ℂ)).mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  exact (attainable_closed f W).mem_of_tendsto q ((invertible_shift A).mono
    fun z e => (h.shift z).polar e k)

end Alignment
end Gibbs
