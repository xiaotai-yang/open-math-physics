import JointAreaLaws.Tree.Moments
import JointAreaLaws.Wire.Vectors

/-! An address-controlled measurement. The state at each word may be
an arbitrary complex vector, for instance entangled with all the leads. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Core Finset Equiv Wire Lower
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 512

variable {C E R : Type} {m n : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Test (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : E → ℝ
  bound : ∀ x, |value x| ≤ ‖x‖^2
  scale : ∀ (a : ℝ) x,value (a • x) = a^2*value x
  diff : ∀ x y, |value x - value y| ≤ ‖x-y‖*(‖x‖+‖y‖)

def silent (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Test E where
  value _ := 0
  bound _ := by simp
  scale _ _ := by simp
  diff _ _ := by simp;positivity

theorem Test.vary (O : Test E) (x y : E) {b : ℝ} (hb : 0 < b) :
    |O.value x - O.value y| ≤ b*‖x-y‖^2 + (‖x‖^2+‖y‖^2)/b := by
  apply (O.diff _ _).trans
  rw [← sub_le_iff_le_add',le_div_iff₀ hb]
  nlinarith [sq_nonneg (b*‖x-y‖-‖x‖),sq_nonneg (b*‖x-y‖-‖y‖)]

variable {X : Type} [Fintype X] [DecidableEq X]

def testOf (M : Op X) (h : M.IsHermitian) (hn : ‖M‖ ≤ 1) : Test (EuclideanSpace ℂ X) where
  value v := form M v
  bound v := by
    apply (Wire.form_abs _ _).trans
    rw [EuclideanSpace.norm_sq_eq]
    exact mul_le_of_le_one_left (mass_nn _) hn
  scale a x := by
    have he : (⇑(a • x)) = (a:ℂ) • ⇑x := by funext i;simp [Complex.real_smul]
    apply (congrArg (form M) he).trans
    rw [form_scalar,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  diff x y := by
    let u := ⇑x
    let v := ⇑y
    have he : form M u - form M v =
        (pair (u-v) (M *ᵥ u)).re + (pair (u-v) (M *ᵥ v)).re := by
      have ht : pair v (M *ᵥ u) = star (pair u (M *ᵥ v)) := by rw [pair_flip v,pair_selfadj h]
      simp only [form_eq,pair_sub,Complex.sub_re,ht,Complex.star_def,Complex.conj_re]
      ring
    have hl (w) := (pair_abs (u-v) (M *ᵥ w)).trans (mul_le_mul_of_nonneg_left
      ((len_op M w).trans (mul_le_of_le_one_left (len_nn w) hn)) (len_nn _))
    rw [he,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hl _) (hl _))

variable [DecidableEq C] (D : Alphabet (Key m) C) (O : Address R m → Test E)

def select (r : R) (v : Node m) (c : C) : Test E :=
  if h : ∃ i, D.code i = c ∧ belongs v i then O (r,h.choose) else silent E

theorem select_code (r : R) (v : Node m) (i : Key m) :
    select D O r v (D.code i) = if belongs v i then O (r,i) else silent E := by
  unfold select
  split
  · rename_i h; rw [D.code.injective h.choose_spec.1,if_pos (by
      rw [← D.code.injective h.choose_spec.1];exact h.choose_spec.2)]
  rename_i h
  exact (if_neg (fun he => h ⟨i,rfl,he⟩)).symm

theorem select_bad {c : C} (h : ¬D.valid c) (r : R) (v : Node m) :
    select D O r v c = silent E :=
  dif_neg (fun ⟨i,hi,_⟩ => h ⟨i,hi⟩)

theorem select_split (r : R) (d : Fin m) (p : Key d.val) (c : C) (w : E) :
    (select D O r (child ⟨d,p,true⟩) c).value w +
    (select D O r (child ⟨d,p,false⟩) c).value w =
    (select D O r ⟨d.castSucc,p⟩ c).value w := by
  by_cases h : D.valid c
  · obtain ⟨i,rfl⟩ := h
    simp only [select_code,belongs_child,parent,color]
    cases he : i d <;> simp [silent]
  simp only [select_bad D O h,silent,add_zero]

theorem select_leaf (r : R) (j : Key m) (c : C) (w : E) :
    (select D O r (leaf j) c).value w = if c = D.code j then (O (r,j)).value w else 0 := by
  by_cases h : D.valid c
  · obtain ⟨i,rfl⟩ := h
    simp only [select_code,belongs_leaf]
    by_cases he : i = j
    · subst j;simp
    rw [if_neg he,if_neg (fun h => he (D.code.injective h))];rfl
  rw [select_bad D O h,if_neg (fun he => h ⟨_,he.symm⟩)];rfl

end JointAreaLaws.Tree
