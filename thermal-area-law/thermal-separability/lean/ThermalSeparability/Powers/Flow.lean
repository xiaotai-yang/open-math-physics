import ThermalSeparability.Powers.Stationary

/-! Move a positive row Gram matrix through a one-parameter group.
The trial path keeps the chosen factorizations fixed and moves only
the final residual. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

structure Flow (A : Type) [Fintype A] [DecidableEq A] where
  U : ℝ → Op A
  H : Op A
  unit : ∀ t, IsUnit (U t)
  deriv : ∀ t, HasDerivAt U (H * U t) t

def rotations (P : Site A) {ρ : State P.L} (h : ρ.Faithful) : Flow A where
  U t := P.inc (cp ρ t)
  H := P.inc (ρ.eval log)
  unit t := (P.inc_unit _).mpr (IsUnit.of_mul_eq_one (cp ρ (-t:ℂ))
    (by rw [cp_mul,add_neg_cancel,cp_full _ h]))
  deriv t := by
    rw [←map_mul]
    apply P.inc_deriv
    simp_rw [cp_exp h,Complex.coe_smul]
    exact hasDerivAt_exp_smul_const' _ _

namespace Flow
variable (U : Flow A) {F : Word A} {S : Plan A} {t : ℝ} {Z : Op A}

def run (X : Op A) (t : ℝ) := push (U.U t) X
def shift (F : Word A) (t s : ℝ) := (product F)⁻¹ * (U.U s * (U.U t)⁻¹) * product F
def move (F : Word A) (t : ℝ) (Z : Op A) (s : ℝ) := push (U.shift F t s) Z
def trial (F : Word A) (t : ℝ) (Z : Op A) (s : ℝ) := total F s (U.move F t Z s)

theorem run_pos (h : X.PosDef) (t : ℝ) : (U.run X t).PosDef := push_pd h (U.unit t)

theorem cont (X : Op A) : Continuous (U.run X) := by
  have k := continuous_iff_continuousAt.mpr fun t => (U.deriv t).continuousAt
  exact (k.mul continuous_const).mul k.matrix_conjTranspose

theorem shift_self (h : Good F) (t : ℝ) : U.shift F t t = 1 := by
  rw [shift,mul_inv (U.unit t),mul_one,inv_mul h.unit]

theorem shift_unit (h : Good F) (t s : ℝ) : IsUnit (U.shift F t s) :=
  ((isUnit_nonsing_inv_iff.mpr h.unit).mul
    ((U.unit s).mul (isUnit_nonsing_inv_iff.mpr (U.unit t)))).mul h.unit

theorem shift_deriv (F : Word A) (t : ℝ) :
    HasDerivAt (U.shift F t) ((product F)⁻¹ * U.H * product F) t := by
  have h := (((U.deriv t).mul_const (U.U t)⁻¹).const_mul (product F)⁻¹).mul_const (product F)
  rw [Matrix.mul_assoc U.H,mul_inv (U.unit t),mul_one] at h
  exact h

theorem trial_self (h : Good F) (Z : Op A) (t : ℝ) : U.trial F t Z t = total F t Z := by
  rw [trial,move,U.shift_self h,push_one]

theorem valid (h : Represents S (U.run X t) F Z) (s : ℝ) :
    Represents S (U.run X s) F (U.move F t Z s) := by
  have hp := h.2.1
  refine ⟨h.1,hp,push_pd h.2.2.1 (U.shift_unit hp _ _),?_⟩
  rw [move,←push_mul,shift,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_inv hp.unit,
    one_mul,push_mul,h.2.2.2,run,← push_mul,Matrix.mul_assoc,inv_mul (U.unit t),mul_one]
  rfl

end Flow

variable {ρ : State A} {F : Word A} {S : Plan A} {t a b : ℝ} {Z : Op A}

def rate (S : Plan A) (ρ : State A) := (S.map fun s => s.v * JointAreaLaws.S (s.D.red ρ)).sum

theorem levy_deriv (h : Fitted ρ t F) (ha : Active (shape F) t) :
    HasDerivAt (levy F) (rate (shape F) ρ) t := by
  induction F with
  | nil => exact hasDerivAt_const t 0
  | cons f F ih =>
    have k := h f List.mem_cons_self
    have hu := ha f.tag List.mem_cons_self
    have hd := fee_deriv (M := fun _ => f.C) k.1 (Eventually.of_forall fun _ => k.1)
      (hasDerivAt_const t f.C) (f.tag.slope t) hu
    rcases k.2 with ⟨e,_⟩|⟨_,e⟩
    · exact (hu.ne' e).elim
    rw [Matrix.mul_zero,Matrix.zero_mul,trace_zero,Complex.zero_re,zero_add,entropyRate_eq k.1 hu,
      S_congr ((soft_mat k.1 _).trans e)] at hd
    exact hd.fun_add (ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      (fun s hs => ha s (List.mem_cons_of_mem _ hs)))

variable [Nonempty A]

def speed (H : Op A) (F : Word A) (ρ : State A) :=
  rate (shape F) ρ + ((ρ.mean ((product F)⁻¹ * H * product F)).re + JointAreaLaws.S ρ)

theorem Flow.trial_deriv (U : Flow A) (hz : Z.PosDef) (ht : 0 < t)
    (h : Fitted (soft hz (2*t)) t F) (ha : Active (shape F) t) :
    HasDerivAt (U.trial F t Z) (speed U.H F (soft hz (2*t))) t := by
  have hd : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2:ℝ)
  have d := (push_fee hz (U.shift_deriv F t) (U.shift_self h.good t) hd
    (by positivity)).div_const 2
  rw [← mul_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at d
  exact (levy_deriv h ha).fun_add d

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem levy_limit (h : Good F) (h₀ : Nonneg (shape F) t)
    (he : ∀ᶠ u in 𝓝[>] t, Nonneg (shape F) u) :
    Tendsto (levy F) (𝓝[>] t) (𝓝 (levy F t)) := by
  induction F with
  | nil => exact tendsto_const_nhds
  | cons f F ih =>
    simp only [shape_cons,Nonneg.cons,good_cons] at h h₀ he
    have d := limit_fee h.1 tendsto_const_nhds (Eventually.of_forall fun _ => h.1)
      ((f.tag.slope t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h₀.1
      (he.mono fun _ hu => hu.1)
    exact d.add (ih h.2 h₀.2 (he.mono fun _ hu => hu.2))

theorem Flow.trial_limit (U : Flow A) (hz : Z.PosDef) (h : Good F) (ht : 0 ≤ t)
    (h₀ : Nonneg (shape F) t) (he : ∀ᶠ u in 𝓝[>] t, Nonneg (shape F) u) :
    Tendsto (U.trial F t Z) (𝓝[>] t) (𝓝 (total F t Z)) := by
  have d := (push_path (U.shift_deriv F t) (U.shift_self h t) Z).continuousAt.tendsto
  rw [U.shift_self h,push_one] at d
  have g : Tendsto (fun x : ℝ => 2*x) (𝓝[>] t) (𝓝 (2*t)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hn : ∀ᶠ u in 𝓝[>] t, 0 ≤ 2*u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_nonneg (by norm_num) (ht.trans (le_of_lt hu))
  have k := limit_fee hz (d.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ => push_pd hz (U.shift_unit h _ _)) g (by positivity) hn
  exact (levy_limit h h₀ he).add (k.div_const 2)

end ThermalSeparability.Powers
