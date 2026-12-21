import ThermalSeparability.Information.Output

/-! Linear scores on disjoint parts of a receiver system. A leaf with
weight q is worth 2 q (score - h) - q². Its optimized value is the
square of the positive advantage. Pairing leaves preserves linearity
without imposing any exchangeability on the input state. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W A B C D : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq W] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq D]

def productBound (M : Op (R × W)) (h : ℝ) : Prop :=
  ∀ (α : State R) (β : State W), ((α.prod β).mean M).re ≤ h

theorem productBound.pt {M : Op (R × W)} {h : ℝ} (hm : productBound M h) :
    productBound (ptRight M) h := by
  intro α β
  let γ := State.ofMatrix β.matᵀ β.psd.transpose (by rw [trace_transpose,β.trace_mat])
  have he : ptRight (α.prod β).mat = (α.prod γ).mat := by
    rw [State.prod_mat,State.prod_mat,show γ.mat = β.matᵀ from State.ofMatrix_mat _ _ _]
    rfl
  have hh := hm α γ
  rw [State.mean,trace_mul_comm,←pt_trace,he,trace_mul_comm]
  exact hh

namespace Receivers

/-- The reference is held fixed. Varying W allows new receivers to
be kept alongside the original ones at each application of a channel. -/
abbrev Panel (R W : Type) := Op (R × W) →ₗ[ℝ] ℝ

def mark (M : Op (R × W)) (q h : ℝ) : Panel R W where
  toFun X := 2*q*((trace (X*M)).re-h*X.trace.re) - q^2*X.trace.re
  map_add' X Y := by
    simp only [Matrix.add_mul,trace_add,Complex.add_re]
    ring
  map_smul' t X := by
    simp only [RingHom.id_apply,smul_mul_assoc,trace_smul,smul_eq_mul]
    have e (z : ℂ) : (t • z).re = t*z.re := by simp
    erw [e,e]
    ring

theorem mark_value (M : Op (R × W)) (q h : ℝ) (ρ : State (R × W)) :
    mark M q h ρ.mat = 2*q*((ρ.mean M).re-h) - q^2 := by
  simp [mark,State.mean]

theorem mark_le (M : Op (R × W)) {q : ℝ} (hq : 0 ≤ q) (h : ℝ) (ρ : State (R × W)) :
    mark M q h ρ.mat ≤ squareGain (ρ.mean M).re h := by
  rw [mark_value]
  exact gain_pair _ _ _ hq

theorem mark_opt (M : Op (R × W)) (h : ℝ) (ρ : State (R × W)) :
    mark M (advantage (ρ.mean M).re h) h ρ.mat = squareGain (ρ.mean M).re h := by
  rw [mark_value, mul_assoc, gain_exact, squareGain]
  ring

/-- Discard the second part of a split. -/
def read (R : Type) (e : A × B ≃ W) : Op (R × W) →ₗ[ℝ] Op (R × A) where
  toFun X := Matrix.of fun i j => ∑ k : B, X (i.1,e (i.2,k)) (j.1,e (j.2,k))
  map_add' X Y := by ext; simp [sum_add_distrib]
  map_smul' r X := by ext; simp [Finset.smul_sum]

def rev (e : A × B ≃ W) := (Equiv.prodComm B A).trans e

def part (ρ : State (R × W)) (e : A × B ≃ W) := pairLeft (onRight ρ e)

theorem part_mat (ρ : State (R × W)) (e : A × B ≃ W) :
    (part ρ e).mat = read R e ρ.mat := by
  ext i j : 1
  rw [part,pairLeft_mat,onRight,State.relabel_mat]; rfl

theorem part_info (ρ : State (R × W)) (e : A × B ≃ W) :
    mutualInfo (part ρ e) ≤ mutualInfo ρ :=
  (pairLeft_info _).trans_eq (onRight_info _ _)

theorem part_ref (ρ : State (R × W)) (e : A × B ≃ W) :
    (left (part ρ e)).mat = (left ρ).mat :=
  (pairLeft_ref _).trans (onRight_left _ _)

theorem rev_read (ρ : State (R × A × B)) :
    read R (rev (Equiv.refl (A × B))) ρ.mat = (pairRight ρ).mat := by
  ext i j : 1
  rw [pairRight_mat]
  rfl

def plus (e : A × B ≃ W) (f : Panel R A) (g : Panel R B) : Panel R W :=
  f.comp (read R e) + g.comp (read R (rev e))

theorem plus_eval (e : A × B ≃ W) (f : Panel R A) (g : Panel R B) (ρ : State (R × W)) :
    plus e f g ρ.mat = f (part ρ e).mat + g (part ρ (rev e)).mat := by
  rw [part_mat,part_mat]
  rfl

/-- The dimension parameter only enters a preliminary boundedness
argument. It disappears from the final estimate. -/
inductive Family (R : Type) [Fintype R] [DecidableEq R] (d : ℕ) :
    {W : Type} → [Fintype W] → [DecidableEq W] → ℕ → Panel R W → Prop where
  | idle {W : Type} [Fintype W] [DecidableEq W] : Family R d (W := W) 0 0
  | leaf {W : Type} [Fintype W] [DecidableEq W] (M : Op (R × W)) (q h : ℝ)
      (hd : Fintype.card W ≤ d) (hm : Admissible M) (hh : productBound M h) (hq : 0 ≤ q) :
      Family R d 1 (mark M q h)
  | join {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
      [DecidableEq A] [DecidableEq B] [DecidableEq W] (e : A × B ≃ W)
      {n m : ℕ} {f : Panel R A} {g : Panel R B} (hf : Family R d n f) (hg : Family R d m g) :
      Family R d (n+m) (plus e f g)

theorem plus_pair (f : Panel R A) (g : Panel R B) (ρ : State (R × A × B)) :
    plus (Equiv.refl _) f g ρ.mat = f (pairLeft ρ).mat + g (pairRight ρ).mat := by
  have he : read R (Equiv.refl (A × B)) ρ.mat = (pairLeft ρ).mat := by
    ext i j : 1
    rw [pairLeft_mat];rfl
  simp only [plus,LinearMap.add_apply,LinearMap.comp_apply,he,rev_read]

end Receivers
end ThermalSeparability
