import ThermalSeparability.Small.Duality

/-! The filter is (I+Z)^{-1/2}. Its disturbance on every extension
is controlled by the same scalar, the expectation of Z. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

theorem scalar (x : ℝ) (h : 0 ≤ x) :
    (√(1+x))⁻¹*(1+x)*(√(1+x))⁻¹ = 1 ∧
    ((√(1+x))⁻¹ - 1)*((√(1+x))⁻¹ - 1) ≤ x := by
  have t := sq_sqrt (show 0 ≤ 1+x by positivity)
  have a : 1 ≤ √(1+x) := by nlinarith [sqrt_nonneg (1+x)]
  have p : 0 < √(1+x) := by positivity
  constructor
  · field_simp
    linarith
  · have b : 0 ≤ 1 - (√(1+x))⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ a)
    have k : 1 - (√(1+x))⁻¹ ≤ √(1+x)-1 := by
      have e := sq_nonneg (√(1+x)-1)
      have g : 2 - √(1+x) ≤ (√(1+x))⁻¹ := by
        rw [←one_div,le_div_iff₀ p]
        nlinarith
      linarith
    nlinarith [pow_le_pow_left₀ b k 2]

theorem spectral_sub {Z : Op Y} (h : Z.IsHermitian) (f g : ℝ → ℝ) :
    hermFn h f - hermFn h g = hermFn h (fun x => f x-g x) := by
  apply sub_eq_iff_eq_add.mpr
  rw [←hermFn_add];simp

theorem normalize {Z : Op Y} (h : Z.PosSemidef) :
    ∃ P : Op Y, P.IsHermitian ∧ Pᴴ*(1+Z)*P = 1 ∧ Pᴴ*P ≤ 1 ∧ (P-1)ᴴ*(P-1) ≤ Z := by
  let f := fun x : ℝ => (√(1+x))⁻¹
  let P := hermFn h.1 f
  have hp : P.IsHermitian := hermFn_isHermitian _ _
  have e : 1+Z = hermFn h.1 (fun x => 1+id x) := by
    rw [hermFn_add,hermFn_one,hermFn_eq_spectral]
  have hc : Pᴴ*(1+Z)*P = 1 := by
    rw [e,hp.eq]
    unfold P
    rw [hermFn_mul,hermFn_mul]
    exact hermFn_eq_one_of_forall _ fun i => (scalar _ (h.eigenvalues_nonneg i)).1
  have h₁ := (sandwich_mono (le_add_of_nonneg_right h.nonneg : (1 : Op Y) ≤ 1+Z) P).trans_eq hc
  rw [mul_one] at h₁
  refine ⟨P,hp,hc,h₁,?_⟩
  rw [Matrix.le_iff,conjTranspose_sub,hp.eq,conjTranspose_one]
  have a : P-1 = hermFn h.1 (fun x => f x - 1) := by
    rw [←hermFn_one h.1];exact spectral_sub h.1 _ _
  have d : Z = hermFn h.1 id := (hermFn_eq_spectral h.1).symm
  rw [a,hermFn_mul]
  conv => arg 1; lhs; rw [d]
  rw [spectral_sub]
  exact hermFn_posSemidef _ fun i => sub_nonneg.mpr (scalar _ (h.eigenvalues_nonneg i)).2

theorem bounded {M : Op Y} (m : M.IsHermitian) (h : Covers 1 M) : ‖M‖ ≤ 1 := by
  apply Gibbs.norm_of_hermitian_tests m zero_le_one
  intro ρ
  have a := mean_mono_re ρ h.1
  have b := mean_mono_re ρ h.2
  rw [State.mean_one,Complex.one_re] at a b
  rw [State.mean,Matrix.mul_neg,trace_neg,Complex.neg_re,←State.mean] at b
  rw [←mean_real ρ m,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp b,a⟩

theorem gentle {P Z : Op Y} (ht : Pᴴ*P ≤ 1) (he : (P-1)ᴴ*(P-1) ≤ Z)
    (ρ : State (A × Y)) (h : ((right ρ).mean Z).re ≤ δ) :
    trNorm (ρ.mat-sndOp A Y P*ρ.mat*(sndOp A Y P)ᴴ) ≤ 2*√δ := by
  have hem := (mean_mono_re (right ρ) he).trans h
  rw [State.mean,←Matrix.mul_assoc,trace_mul_cycle] at hem
  have h' := Repair.hit_bound (flipState ρ) ht (δ:=δ) (by rw [flip_left];exact hem)
  rw [tr_reverse,←sx_one,←sx_relabel 1 _ (Equiv.prodComm Y A),sx_one,submatrix_sub,Pi.sub_apply,Pi.sub_apply,
    ←submatrix_mul_equiv _ _ _ (Equiv.prodComm Y A),←submatrix_mul_equiv _ _ _ (Equiv.prodComm Y A),
    ←conjTranspose_submatrix]
  have v : (sndOp A Y P).submatrix (Equiv.prodComm Y A) (Equiv.prodComm Y A) = fstOp Y A P := by
    simp [sndOp,onFactor_apply,submatrix_submatrix];rfl
  rw [v]
  rw [Repair.hit,flipState,State.relabel_mat] at h'
  exact h'

end ThermalSeparability.Small
