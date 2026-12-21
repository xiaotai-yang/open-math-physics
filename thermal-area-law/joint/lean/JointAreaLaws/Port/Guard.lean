import JointAreaLaws.Port.Slide

/-! A bound on the scalar transfer after replacing a prescribed set of selectors by arbitrary matrix units. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Process Kernel Loop Boundary
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n d : ℕ} [NeZero d]
    {E : Finset I → Energy (I → X × Y × Z)} {P : I → Data d J X Y Z}
    {p : Perm I} {B : I → Op (Z × Y)} {z : ℂ} {r c w u : ℝ}

def Guard (p : Perm I) (s : I → J → ℂ) (T : I → Op J) (C M : ℝ) :=
  ∀ S : Finset I,∀ a b : I → J,‖value p (fun i => letThrough s S a b i * T i)‖ ≤ C^S.card * M

def mask (w : ℝ) (s : Finset I) (i : I) (j : Double J) : ℂ := strength w s i j.1

omit [Fintype I] [DecidableEq X] [Nonempty X] in
theorem square_eq (w : ℝ) (s : Finset I) (i : I) (T : FlagTile J X) :
    square w s i T = diagonal (mask w s i)*data T := by
  ext;rw [diagonal_mul];rfl

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem mask_bound (hw : 0 < w) (hw' : w ≤ 1) (s : Finset I) (i : I) (j : Double J) :
    ‖mask w s i j‖ ≤ 1 := by
  rw [mask,Complex.norm_real,Real.norm_eq_abs,strength];split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

omit [Fintype I] [Fintype J] [DecidableEq X] [Nonempty X] in
theorem unmask (p : Perm I) (s S : Finset I) (hw : 0 < w) (j : J) (a b : I → Double J)
    (T : I → FlagTile J X) :
    Port.change p (mask w s) S (fixed j) a b (fun i => data (T i)) =
      fun i => ((if i ∈ S then (w^2)⁻¹ else 1 : ℝ):ℂ) • masked p s S w j a b T i := by
  funext i;ext l k
  by_cases hi : i ∈ S
  · by_cases hl : l = fixed j
    · subst l
      simp only [Port.change,masked,of_apply,Matrix.smul_apply,smul_eq_mul,hi,if_true,
        show strength w s i (fixed j).1 = w^2 from rfl,one_mul,
        Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀
          (Complex.ofReal_ne_zero.mpr (by positivity : w^2 ≠ 0))]
    simp [Port.change,masked,broken,hi,hl]
  simp [Port.change,masked,hi,mask]

theorem guarded (h : Stable n p B P E z r c) (ht : ticks n*z.re = 1/2)
    (hw : 0 < w) (he : Fintype.card I*(r/w) ≤ 1) (j : J) (s : Finset I) :
    Guard p (mask w s) (fun i => data (tables n p B P j i)) ((w^2)⁻¹*(c^3)^2)
      ((exp 2)^2*total w E (upper s)) := by
  intro S a b
  rw [rewire p _ _ (fixed j),unmask p s S hw j a b (tables n p B P j),constants,
    norm_mul,← Complex.ofReal_prod,← prod_filter,filter_mem_eq_inter,univ_inter,
    prod_const,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.masked_bound ht hw he j s S a b) (by positivity)


end JointAreaLaws.Port
