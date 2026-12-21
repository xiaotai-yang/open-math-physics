import ThermalSeparability.Powers.Spin

/-! A cost for moving an observable through the string of marginal powers.
The cost is additive, vanishes for interior and exterior terms, and
controls a quadratic real error for every Hermitian observable. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {ρ : State A} {t w K : ℝ} {z : ℂ} {S T : Plan A} {F : Word A}

def charge (S : Plan A) (t w : ℝ) (X : Op A) (K : ℝ) :=
  ∀ ρ : State A, ρ.Faithful → ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖gap S t w ρ X z‖ ≤ K

def probe (S : Plan A) (t w : ℝ) (ρ : State A) (z : ℂ) : Op A →ₗ[ℂ] ℂ where
  toFun X := gap S t w ρ X z
  map_add' X Y := by
    have h : spin ρ t w z S (X+Y) = spin ρ t w z S X + spin ρ t w z S Y := by
      induction S generalizing X Y with
      | nil => rfl
      | cons s S ih =>
        rw [spin,turn,Matrix.mul_add,Matrix.add_mul,ih];rfl
    rw [gap,h,State.mean_add,State.mean_add,gap,gap]
    abel
  map_smul' c X := by
    have h : spin ρ t w z S (c • X) = c • spin ρ t w z S X := by
      induction S generalizing X with
      | nil => rfl
      | cons s S ih => rw [spin,turn,Matrix.mul_smul,Matrix.smul_mul,ih];rfl
    rw [gap,h,State.mean_smul,State.mean_smul,gap,smul_eq_mul,mul_sub,RingHom.id_apply]

theorem charge.mono (h : charge S t w X K) {D : ℝ} (g : K ≤ D) : charge S t w X D :=
  fun ρ hp z hl hr => (h ρ hp z hl hr).trans g

theorem charge.scale (h : charge S t w X K) (c : ℂ) :
    charge S t w (c • X) (‖c‖*K) := by
  intro ρ hp z hl hr
  change ‖probe S t w ρ z (c • X)‖ ≤ _
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ hp _ hl hr) (norm_nonneg _)

theorem charge.sum {I : Type} {f : I → Op A} {c : I → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, charge S t w (f i) (c i)) :
    charge S t w (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  intro ρ hp z hl hr
  change ‖probe S t w ρ z _‖ ≤ _
  rw [map_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi ρ hp z hl hr)

theorem charge.add (h : charge S t w X K) {D : ℝ} (g : charge S t w Y D) :
    charge S t w (X+Y) (K+D) := by
  intro ρ hp z hl hr
  change ‖probe S t w ρ z _‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (h _ hp _ hl hr) (g _ hp _ hl hr))

theorem charge.one (S : Plan A) (t w : ℝ) : charge S t w 1 0 := by
  intro ρ hp z hl hr
  rw [gap,path_spin hp,mul_one,inv_mul (path_unit hp _ _ _ _),sub_self,norm_zero]

theorem charge.central (S : Plan A) (t w : ℝ) (c : ℂ) :
    charge S t w (c • 1) 0 := by
  simpa only [mul_zero] using (charge.one (A:=A) S t w).scale c

theorem charge.disk (h : charge S t w X K) (g : X.IsHermitian) (hp : ρ.Faithful) :
    Analysis.DiskBound (gap S t w ρ X) K := by
  intro z hz
  rcases le_total 0 z.re with e|e
  · exact h ρ hp z e ((Complex.re_le_norm _).trans hz)
  have k := h ρ hp (-star z) (by simp [e]) ((Complex.re_le_norm _).trans (by simpa using hz))
  rwa [←gap_star g,norm_star] at k

theorem charge.price (h : charge S t w X K) (g : X.IsHermitian) (hp : ρ.Faithful)
    (hf : Fitted ρ t F) (e : shape F = S) (hw : 0 < w) (hb : w ≤ 1/2) :
    |(ρ.mean ((product F)⁻¹ * X * product F)).re - (ρ.mean X).re| ≤ 16*K*w^2 := by
  subst S
  have hm := (h.disk g hp).real_part (gap_diff hp _ _ _ _) (z:=w)
    (by rwa [Complex.norm_real,norm_of_nonneg hw.le]) (by
      have k := congrArg Complex.re (gap_star g (shape F) t w ρ w)
      simpa using k.symm)
  rw [gap,gap,spin_zero hp,sub_self,Complex.zero_re,sub_zero,Complex.sub_re,
    Complex.norm_real,norm_of_nonneg hw.le] at hm
  rwa [hf.spin hp hw]

end ThermalSeparability.Powers
