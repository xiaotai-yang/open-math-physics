import JointAreaLaws.Step.Interior

/-! Splitting an endpoint Euler gate over one small register. The alphabet uses a blank and one pair of register values, with zero-weight padding. -/
noncomputable section
namespace JointAreaLaws.Step
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel
variable {X A I J : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype I] [Fintype J]

structure Side (I X A : Type) where
  weight : I → ℝ
  outside : I → Op X
  inside : I → Op A

namespace Side

def value (P : Side I X A) :=
  ∑ i,((P.weight i:ℂ)^2) • (P.outside i ⊗ₖ P.inside i)

structure Valid (P : Side I X A) (u : ℝ) : Prop where
  l : ∀ i,‖P.outside i‖ ≤ 1
  r : ∀ i,‖P.inside i‖ ≤ 1
  w : Bounded P.weight u

variable (f : I ↪ J) (P : Side I X A) {u : ℝ}

def pad : Side J X A where
  weight := Function.extend f P.weight (fun _ => 0)
  inside := Function.extend f P.inside (fun _ => 0)
  outside := Function.extend f P.outside (fun _ => 0)

omit [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A] [Nonempty A] in
theorem pad_val : (pad f P).value = P.value := by
  rw [value,value]
  symm
  apply Fintype.sum_of_injective f f.injective
  · intro j hj
    simp [pad,Function.extend_apply' _ _ j hj]
  · intro i;simp [pad,f.injective.extend_apply]

omit [Nonempty X] [Nonempty A] in
theorem Valid.pad {P : Side I X A} (h : Valid P u) (f : I ↪ J) :
    Valid (Side.pad f P) u := by
  constructor
  · intro j
    by_cases he : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := he;simpa [Side.pad,f.injective.extend_apply] using h.l i
    simp [Side.pad,Function.extend_apply' _ _ j he]
  · intro j
    by_cases he : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := he;simpa [Side.pad,f.injective.extend_apply] using h.r i
    simp [Side.pad,Function.extend_apply' _ _ j he]
  apply le_trans _ h.w
  exact ge_of_eq (Fintype.sum_of_injective f f.injective _ _
    (by intro j hj;simp [Side.pad,Function.extend_apply' _ _ j hj])
    (by intro i;simp [Side.pad,f.injective.extend_apply]))

def part (L : Op (X × A)) (a b : A) :=
  L.submatrix (fun x => (x,a)) (fun y => (y,b))

omit [Nonempty A] in
theorem isolate (a : A) :
    let U := (1:Op (X × A)).submatrix id (fun x => (x,a))
    opNorm U = 1 := by
  intro U
  have he : Uᴴ * U = 1 := by
    unfold U;rw [conjTranspose_submatrix,conjTranspose_one]
    ext i j;simp [Matrix.mul_apply,one_apply,mul_ite]
  have hn := opNorm_conjTranspose_mul_self U
  rw [he,opNorm_one] at hn
  nlinarith [opNorm_nonneg U]

omit [Nonempty A] in
theorem part_norm (L : Op (X × A)) (a b : A) : ‖part L a b‖ ≤ ‖L‖ := by
  let U (a : A) := (1:Op (X × A)).submatrix id (fun x => (x,a))
  have he : part L a b = (U a)ᴴ * L * U b := by
    unfold U;rw [conjTranspose_submatrix,conjTranspose_one]
    ext i j;simp [part,Matrix.mul_apply,one_apply,ite_mul,mul_ite]
  rw [he]
  refine (opNorm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)).trans_eq ?_)
  rw [opNorm_conjTranspose,show opNorm (U a) = 1 from isolate a,
    show opNorm (U b) = 1 from isolate b,one_mul,mul_one];rfl

omit [Fintype X] [DecidableEq X] [Nonempty X] [Nonempty A] in
theorem part_sum (L : Op (X × A)) :
    ∑ p : A × A, part L p.1 p.2 ⊗ₖ Matrix.single p.1 p.2 (1:ℂ) = L := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [Matrix.sum_apply,Fintype.sum_prod_type,part,single_apply,ite_and,mul_ite,
    kroneckerMap_apply]

abbrev Alpha (A : Type) := Option (A × A)

def split (L : Op (X × A)) (z : ℂ) (q : ℝ) : Side (Alpha A) X A where
  weight p := p.elim 1 (fun _ => q)
  outside p := p.elim 1 (fun ij => (z/(q:ℂ)^2) • part L ij.1 ij.2)
  inside p := p.elim 1 (fun ij => Matrix.single ij.1 ij.2 1)

omit [Fintype X] [Nonempty X] [Nonempty A] in
theorem split_value (L : Op (X × A)) (z : ℂ) {q : ℝ} (hq : 0 < q) :
    (split L z q).value = 1 + z • L := by
  rw [value,Fintype.sum_option]
  simp only [split,Option.elim_none,Option.elim_some,Complex.ofReal_one,one_pow,one_smul,
    one_kronecker_one,Matrix.smul_kronecker,smul_smul,
    mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hq.ne')),← Finset.smul_sum]
  rw [part_sum]

theorem split_valid (L : Op (X × A)) (z : ℂ) {q : ℝ} (hq : 0 < q)
    (h : ‖z‖*‖L‖ ≤ q^2) (hu : Fintype.card (A × A)*q^2 ≤ u) :
    Valid (split L z q) u := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|⟨a,b⟩)
    · exact norm_one.le
    change ‖(z/(q:ℂ)^2) • part L a b‖ ≤ 1
    rw [norm_smul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq.le,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_left (part_norm L a b) (norm_nonneg _)).trans h
  · rintro (_|⟨a,b⟩)
    · exact norm_one.le
    change opNorm (Matrix.single a b (1:ℂ)) ≤ 1
    rw [← sx_zero,sx_single _ le_rfl]
  rw [Bounded,Fintype.sum_option]
  simp only [split,Option.elim_none,Option.elim_some,one_pow,sum_const,card_univ,nsmul_eq_mul]
  rw [sq (exp u),← exp_add]
  exact le_trans (by have : 0 ≤ u := le_trans (by positivity) hu;linarith : 1 + _ ≤ u+u+1)
    (add_one_le_exp _)

end Side


end JointAreaLaws.Step
