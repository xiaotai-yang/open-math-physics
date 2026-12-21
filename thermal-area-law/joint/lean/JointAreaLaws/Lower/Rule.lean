import JointAreaLaws.Lower.Energy
import JointAreaLaws.Algebra

/-!
A reversible, signed and reweighted rewriting rule. The associated term
is a square of a difference. Every orbit has one or two states.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Equiv Gibbs CkgGap Finset
open scoped Matrix.Norms.L2Operator Kronecker

structure Rule (X : Type) where
  jump : X → X
  sign : X → Bool
  amp : X → ℝ
  invol : Function.Involutive jump
  bounded : ∀ x, |amp x| ≤ 1

namespace Rule
variable {X Y : Type} (r : Rule X)

def Factors (f : X → Y) : Prop :=
  ∀ x x', f x = f x' →
    f (r.jump x) = f (r.jump x') ∧ r.sign x = r.sign x' ∧ r.amp x = r.amp x'

def Maps (t : Rule Y) (f : X → Y) : Prop :=
  ∀ x, t.jump (f x) = f (r.jump x) ∧ t.sign (f x) = r.sign x ∧ t.amp (f x) = r.amp x

/-- Give unobserved patterns the identity move with positive sign. -/
theorem factor {f : X → Y} (h : r.Factors f) : ∃ t : Rule Y, r.Maps t f := by
  classical
  let val (y : Y) : Y × Bool × ℝ :=
    if he : ∃ x, f x = y then
      (f (r.jump he.choose),r.sign he.choose,r.amp he.choose)
    else (y,false,1)
  have hx (x : X) : val (f x) = (f (r.jump x),r.sign x,r.amp x) := by
    have he : ∃ z, f z = f x := ⟨x,rfl⟩
    rw [show val (f x) = _ from dif_pos he]
    obtain ⟨ha,hb,hc⟩ := h _ _ he.choose_spec
    rw [ha,hb,hc]
  refine ⟨⟨fun y => (val y).1, fun y => (val y).2.1, fun y => (val y).2.2, ?_, ?_⟩,?_⟩
  · intro y
    by_cases he : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := he
      simp only [hx,r.invol x]
    simp [val,he]
  · intro y
    by_cases he : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := he
      simp only [hx]
      exact r.bounded x
    simp [val,he]
  · intro x; simp only [hx,and_self]

def phase (b : Bool) : ℂ := if b then -1 else 1

theorem phase_norm (b : Bool) : ‖phase b‖ = 1 := by cases b <;> simp [phase]

def difference (v : X → ℂ) (x : X) :=
  (r.amp x : ℂ) * v x - phase (r.sign x) * ((r.amp (r.jump x) : ℂ) * v (r.jump x))

theorem map_difference {t : Rule Y} {f : X → Y} (h : r.Maps t f) (v : Y → ℂ) (x : X) :
    t.difference v (f x) = r.difference (v ∘ f) x := by
  simp only [difference,(h x).1,(h x).2.1,(h x).2.2,(h (r.jump x)).2.2,Function.comp_apply]

theorem jump_out {t : Rule Y} {f : X → Y} (h : r.Maps t f) (y : Y) (hy : y ∉ Set.range f) :
    t.jump y ∉ Set.range f := by
  rintro ⟨x,hx⟩
  exact hy ⟨r.jump x, by rw [← (h x).1,hx,t.invol y]⟩

variable [Fintype X] [DecidableEq X]

def shift : Op X := Matrix.of fun i j => if r.jump i = j then 1 else 0

omit [Fintype X] in
theorem shift_entry (i j : X) : r.shift i j = if r.jump i = j then 1 else 0 := rfl

omit [Fintype X] in
theorem shift_star : r.shiftᴴ = r.shift := by
  ext i j
  have he : r.jump j = i ↔ r.jump i = j :=
    ⟨fun h => by rw [← h,r.invol], fun h => by rw [← h,r.invol]⟩
  simp [conjTranspose_apply,shift_entry,he,apply_ite (star : ℂ → ℂ)]

@[simp] theorem shift_apply (v : X → ℂ) (i : X) : (r.shift *ᵥ v) i = v (r.jump i) := by
  simp [mulVec,dotProduct,shift_entry,ite_mul]

theorem shift_unit : r.shift ∈ unitary (Op X) := by
  have he : r.shift * r.shift = 1 := by
    apply mulVec_injective
    funext v i
    rw [← mulVec_mulVec,shift_apply,shift_apply,r.invol,one_mulVec]
  change r.shiftᴴ * r.shift = 1 ∧ r.shift * r.shiftᴴ = 1
  rw [shift_star,he];simp

theorem diag_norm {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : ‖diagonal f‖ ≤ 1 := by
  change opNorm _ ≤ _
  rw [opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf

def matrix := (1 - diagonal (fun i => phase (r.sign i)) * r.shift) *
  diagonal (fun i => (r.amp i : ℂ))

theorem matrix_apply (v : X → ℂ) : r.matrix *ᵥ v = r.difference v := by
  funext i
  simp only [matrix,← mulVec_mulVec,sub_mulVec,one_mulVec,Pi.sub_apply,mulVec_diagonal,
    shift_apply,difference]

theorem matrix_norm [Nonempty X] : ‖r.matrix‖ ≤ 2 := by
  have h₁ : ‖diagonal (fun i => (r.amp i : ℂ))‖ ≤ 1 :=
    diag_norm fun i => by rw [Complex.norm_real,Real.norm_eq_abs];exact r.bounded i
  have h₂ : ‖diagonal (fun i => phase (r.sign i))‖ ≤ 1 :=
    diag_norm fun _ => (phase_norm _).le
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_)
  rw [mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  have ht := norm_mul_le (diagonal (fun i => phase (r.sign i))) r.shift
  rw [show ‖r.shift‖ = 1 from opNorm_unitary r.shift_unit,mul_one] at ht
  linarith

def term := r.matrixᴴ * r.matrix

theorem term_norm [Nonempty X] : ‖r.term‖ ≤ 4 := by
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  nlinarith [r.matrix_norm, norm_nonneg r.matrix]

theorem term_star : r.termᴴ = r.term := by simp [term]

theorem term_form (v : X → ℂ) : form r.term v = ∑ x, ‖r.difference v x‖^2 := by
  rw [term,form_gram,matrix_apply];rfl

end Rule
end JointAreaLaws.Lower
