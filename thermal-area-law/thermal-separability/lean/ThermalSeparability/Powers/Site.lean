import ThermalSeparability.Powers.Strict

/-!
A row support comes with its tensor coordinates. The order on supports
is inclusion of the corresponding operator algebras.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}


structure Site (A : Type) where
  L : Type
  R : Type
  [leftFin : Fintype L]
  [rightFin : Fintype R]
  [leftDec : DecidableEq L]
  [rightDec : DecidableEq R]
  [leftPop : Nonempty L]
  [rightPop : Nonempty R]
  split : L × R ≃ A

attribute [instance] Site.leftFin Site.rightFin Site.leftDec Site.rightDec Site.leftPop Site.rightPop

namespace Site
variable (P Q : Site A)

abbrev inc : Op P.L →⋆ₐ[ℂ] Op A := includeAt P.split
def red (ρ : State A) := left (ρ.relabel P.split)
def Contains (T : Op A) : Prop := ∃ L, P.inc L = T
def Before (P Q : Site A) : Prop := ∀ T, Q.Contains (P.inc T)

theorem red_mat (ρ : State A) : (P.red ρ).mat = restrictTo P.split ρ.mat := by
  rw [red,left_mat,State.relabel_mat]; rfl

theorem mean (ρ : State A) (T : Op P.L) : ρ.mean (P.inc T) = (P.red ρ).mean T := by
  rw [State.mean,State.mean,P.red_mat,restrict_pair]

theorem faithful {ρ : State A} (h : ρ.Faithful) : (P.red ρ).Faithful :=
  faithful_left (faithful_relabel h _)

theorem inc_unit (T : Op P.L) : IsUnit (P.inc T) ↔ IsUnit T := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have g : (restrictTo P.split (1 : Op A)).PosDef := by
    rw [restrictTo,submatrix_one_equiv]
    exact posDef_matPtrace2 PosDef.one
  have e : IsUnit (restrictTo P.split (P.inc T)⁻¹ * T) := by
    rw [←restrict_mul, inv_mul h]
    exact g.isUnit
  exact (IsUnit.mul_iff.mp e).2

theorem inc_inverse {T : Op P.L} (h : IsUnit T) : (P.inc T)⁻¹ = P.inc T⁻¹ := by
  apply (P.inc_unit T |>.mpr h).mul_right_cancel
  rw [inv_mul ((P.inc_unit T).mpr h),←map_mul,inv_mul h,map_one]

theorem continuous_inc : Continuous P.inc :=
  P.inc.toAlgHom.toLinearMap.continuous_of_finiteDimensional

theorem inc_deriv {M : ℝ → Op P.L} {s : ℝ} {T : Op P.L} (h : HasDerivAt M T s) :
    HasDerivAt (fun x => P.inc (M x)) (P.inc T) s := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op P.L)
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op A)
  exact (P.inc.toAlgHom.toLinearMap.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h

variable {P Q}

theorem Before.refl (P : Site A) : P.Before P := fun T => ⟨T,rfl⟩

theorem Before.trans {R : Site A} (h : P.Before Q) (g : Q.Before R) : P.Before R := by
  intro T
  obtain ⟨U,e⟩ := h T
  rw [←e]; exact g _

theorem Contains.mono {T : Op A} (h : P.Contains T) (g : P.Before Q) : Q.Contains T := by
  obtain ⟨U,rfl⟩ := h
  exact g _

theorem Contains.mul {T U : Op A} (h : P.Contains T) (g : P.Contains U) : P.Contains (T*U) := by
  obtain ⟨B,rfl⟩ := h
  obtain ⟨C,rfl⟩ := g
  exact ⟨B*C,map_mul _ _ _⟩

theorem Contains.inv {T : Op A} (h : P.Contains T) (k : IsUnit T) : P.Contains T⁻¹ := by
  obtain ⟨B,rfl⟩ := h
  exact ⟨B⁻¹,(P.inc_inverse ((P.inc_unit _).mp k)).symm⟩

theorem Contains.one (P : Site A) : P.Contains 1 := ⟨1,map_one _⟩

theorem expectation {ρ : State A} {T : Op A} (h : P.Contains T) {C : Op P.L}
    (hc : IsUnit C) (hk : C * (P.red ρ).mat = (P.red ρ).mat * C) :
    ρ.mean ((P.inc C)⁻¹ * T * P.inc C) = ρ.mean T := by
  obtain ⟨Y,rfl⟩ := h
  rw [P.inc_inverse hc,←map_mul,←map_mul,P.mean,P.mean,State.mean,State.mean,
    ←Matrix.mul_assoc,trace_mul_cycle,hk,←Matrix.mul_assoc,Matrix.mul_assoc _ C C⁻¹,
    mul_inv hc,mul_one]

end Site

structure Slot (A : Type) where
  D : Site A
  u : ℝ → ℝ
  v : ℝ
  slope : ∀ t, HasDerivAt u v t

def fixed (P : Site A) (w : ℝ) : Slot A := ⟨P,fun _ => w,0, fun _ => hasDerivAt_const _ _⟩

structure Factor (A : Type) where
  tag : Slot A
  C : Op tag.D.L

namespace Factor
variable (f : Factor A)

def op := f.tag.D.inc f.C
def amount (t : ℝ) := fee (f.tag.u t) f.C
def good := f.C.PosDef
def normal := f.C.PosSemidef ∧ ‖f.C‖ = 1

theorem unit (h : f.good) : IsUnit f.op := (f.tag.D.inc_unit _).mpr h.isUnit
theorem valid (h : f.normal) (g : IsUnit f.op) : f.good :=
  h.1.posDef_iff_isUnit.mpr ((f.tag.D.inc_unit _).mp g)
theorem supported : f.tag.D.Contains f.op := ⟨_,rfl⟩
omit [Fintype A] [DecidableEq A] in
theorem cost_nonneg (t : ℝ) (h : f.normal) (g : f.good) : 0 ≤ f.amount t := by
  simpa only [h.2,log_one] using fee_lower g (f.tag.u t)

end Factor
end ThermalSeparability.Powers
