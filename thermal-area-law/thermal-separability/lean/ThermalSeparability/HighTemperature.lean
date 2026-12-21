import ThermalSeparability.Hot.Induction

/-!
# Exact thermal separability

This proves Theorem 5 of the revision and the cutoff (28) of the supplied
draft. No constraint on the number of terms incident at a site is imposed.
The total incident operator norm is the one in `Box.Local`.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws Real
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {D d r k : ℕ} {Λ : Box D d} {b : ℝ}
namespace Hot

def atom (c : Colors Λ) := ket (word Λ (factors c))

def palette (Λ : Box D d) : Set (Op Λ.Config) :=
  {M | ∃ c : Colors Λ, 0 < (atom c).trace.re ∧ M = (atom c).trace.re⁻¹ • atom c}

theorem palette_finite : (palette Λ).Finite := by
  apply (Set.finite_range (fun c : Colors Λ => (atom c).trace.re⁻¹ • atom c)).subset
  rintro M ⟨c,_,rfl⟩
  exact ⟨c, rfl⟩

theorem atom_real (c : Colors Λ) : ((atom c).trace.re : ℂ) = (atom c).trace := by
  have h := (Complex.nonneg_iff.mp (ket_psd (word Λ (factors c))).trace_nonneg).2
  apply Complex.ext
  · rfl
  · exact h

theorem normalized {c : Colors Λ} (hc : 0 < (atom c).trace.re) :
    ((atom c).trace.re⁻¹ • atom c).trace = 1 := by
  refine (congrArg Matrix.trace (Complex.coe_smul (atom c).trace.re⁻¹ (atom c)).symm).trans ?_
  rw [Matrix.trace_smul,smul_eq_mul,Complex.ofReal_inv]
  have hn : (atom c).trace ≠ 0 := by
    rw [← atom_real c]
    exact Complex.ofReal_ne_zero.mpr hc.ne'
  rw [atom_real c,inv_mul_cancel₀ hn]

theorem palette_full {ρ : State Λ.Config} (h : ρ.mat ∈ convexHull ℝ (palette Λ)) :
    FullySeparable Λ ρ := by
  apply convexHull_mono _ h
  rintro X ⟨c,hc,rfl⟩
  exact ⟨normalized hc, factors c, _, (inv_pos.mpr hc).le, (Complex.coe_smul _ _).symm⟩

def symTest (f : Op Λ.Config →L[ℝ] ℝ) (u : ℝ) : Test Λ where
  toFun X := (f X + f Xᴴ) / 2 - u * X.trace.re
  map_add' X Y := by
    simp only [map_add, conjTranspose_add,trace_add,Complex.add_re]
    ring
  map_smul' t X := by
    simp only [RingHom.id_apply,conjTranspose_smul,star_trivial,trace_smul,map_smul,
      smul_eq_mul]
    have e : (t • X.trace).re = t * X.trace.re := by simp
    erw [e]
    ring

theorem sep_finite {ρ : State Λ.Config}
    (h : ∀ F : Test Λ, Valid univ F → 0 ≤ F ρ.mat) :
    ρ.mat ∈ convexHull ℝ (palette Λ) := by
  by_contra ho
  obtain ⟨f,u,hl,hr⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (palette_finite.isCompact_convexHull ℝ).isClosed ho
  let F := symTest f u
  have hv : Valid univ F := by
    constructor
    · intro X _
      simp only [F,symTest,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_conjTranspose,
        trace_conjTranspose,Complex.star_def,Complex.conj_re]
      ring
    intro c
    rw [partialWord_univ]
    change 0 ≤ symTest f u (atom c)
    have hp : (atom c).PosSemidef := ket_psd _
    rcases (Complex.nonneg_iff.mp hp.trace_nonneg).1.eq_or_lt with he|he
    · have hz : atom c = 0 := hp.trace_eq_zero_iff.mp (by rw [← atom_real c, ← he]; simp)
      rw [hz,map_zero]
    have hg := hr ((atom c).trace.re⁻¹ • atom c)
      (subset_convexHull ℝ (palette Λ) ⟨c,he,rfl⟩)
    rw [map_smul,smul_eq_mul,inv_mul_eq_div,lt_div_iff₀ he] at hg
    change 0 ≤ (f (atom c) + f (atom c)ᴴ)/2 - u * (atom c).trace.re
    rw [hp.1]
    linarith
  have hn := h F hv
  change 0 ≤ (f ρ.mat + f ρ.matᴴ)/2 - u * ρ.mat.trace.re at hn
  rw [ρ.psd.1, ρ.trace_mat, Complex.one_re] at hn
  linarith

end Hot

open Hot

/-- A finite alphabet of pure product states already suffices. -/
theorem high_temperature_palette (H : Λ.Local r b) (hb : 0 ≤ b)
    (hk : 1 ≤ k) (hsize : Few H k) (hsmall : 4*k*(4*(d:ℝ))^k*b ≤ 1) :
    H.σ.mat ∈ convexHull ℝ (palette Λ) := by
  apply sep_finite
  intro F hF
  have h := (induction_bound H hsize hk le_rfl hb hsmall univ F hF).pos
  rw [E_top, Complex.coe_smul,map_smul,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h H.E.Z_pos

/-- Theorem 5. Valid for all positive support bounds k, including k = 1. -/
theorem high_temperature (H : Λ.Local r b) (hb : 0 ≤ b)
    (hk : 1 ≤ k) (hsize : Few H k) (hsmall : 4*k*(4*(d:ℝ))^k*b ≤ 1) :
    FullySeparable Λ H.σ :=
  palette_full (high_temperature_palette H hb hk hsize hsmall)

/-- The original manuscript's threshold 1/(2 e k (4d)^k). -/
theorem draft_cutoff (H : Λ.Local r b) (hb : 0 ≤ b) (hk : 1 ≤ k) (hsize : Few H k)
    (hc : b ≤ 1 / (2 * exp 1 * k * (4*(d:ℝ))^k)) : FullySeparable Λ H.σ := by
  have hd : 0 < d := Λ.size_pos
  have hk' : 0 < k := hk
  rw [le_div_iff₀ (by positivity)] at hc
  apply high_temperature H hb hk hsize
  have h : 4 ≤ 2 * exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [mul_comm _ b]
  exact le_trans (by gcongr) hc

/-- The uniform cutoff depends only on the geometry and the site dimension. -/
def threshold (D d r : ℕ) : ℝ := 1 / (4 * (↑((2*r+1)^D) : ℝ) * (4*(d:ℝ))^((2*r+1)^D))

theorem threshold_pos (D r : ℕ) (hd : 0 < d) : 0 < threshold D d r := by
  unfold threshold
  positivity

theorem high_temperature_range (H : Λ.Local r b) (hb : 0 ≤ b)
    (hc : b ≤ threshold D d r) : FullySeparable Λ H.σ := by
  have hd : 0 < d := Λ.size_pos
  have hk : 0 < (2*r+1)^D := by positivity
  apply high_temperature H hb hk (fun Z hZ => Box.card_range (H.range Z hZ))
  rw [mul_comm _ b]
  exact (le_div_iff₀ (by positivity)).mp hc

end ThermalSeparability
