import LocalExpectations.DigitSteps
import LocalExpectations.BranchVector
import LocalExpectations.RandomChoices
import GibbsDepth.OrderCriterion
import GibbsDepth.Assembly

/-!
# The operators of the boxes and of the refinements

This file contains the matrices of Section 4.3 at one position, at the positions of a box, and at an opened
disk.

**One position.** Let `K K†` agree with the reference `S` in relative order, up to `μ` (`IsCut`). For a random
number `b` the paper uses `Y = √S (1 + b B) √S`. We write it as `Y = S + (b / μ) (K K† - S)`, `interp`, so no
square root of `S` is needed. The effect `K⁻¹ Y K⁻†`, `effect`, is an affine function of `b`, and it is `1`
for `b = μ`. The operator of the boxes is a matrix `G` with `G† G = effect`, `root`. The small change `H` with
`Y = H S H†` is `congGate`. Both are chosen as functions of the matrices at this position only.

**A box.** When a box is revealed, the numbers at its positions change from `b'` to `b`, and the step
multiplies by `G(b) G(b')⁻¹` at every position, `ratio`. The products of effects are multi-affine in the
numbers, so the moments of the random choices show that the step is an isometry, `sum_box_gram`.

**A refinement.** The operator `H† K⁻† G⁻¹`, `refineOp`, replaces the root by the components of the reference:
`refineOp_gram`.

**An opened disk.** The adjoint of the replacement of a disk prepares pairs in the registers `1` and `2` and
applies the adjoint of the amplitude to the columns, `diskRep`. Its Gram matrix is the outside weight on the
copy, `diskRep_gram`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

namespace LocalMeasurement

/-! ### The matrices at one position -/

section Position
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {K S E : Op V q} {μ b b' ζ : ℝ}

open Classical in
/-- An invertible matrix `R` on the sites `Z` with `R† R = E`. It is the identity for `E = 1`. -/
def root (Z : Finset V) (E : Op V q) : Op V q :=
  if E = 1 then 1 else if h : ∃ R : Op V q, SupportedOn Z R ∧ Rᴴ * R = E then h.choose else 1

theorem root_one : root Z (1 : Op V q) = 1 := if_pos rfl

theorem root_spec [NeZero q] (hE : E.PosDef) (hZ : SupportedOn Z E) :
    SupportedOn Z (root Z E) ∧ (root Z E)ᴴ * root Z E = E ∧ IsUnit (root Z E) := by
  have h₁ : SupportedOn Z (root Z E) ∧ (root Z E)ᴴ * root Z E = E := by
    by_cases h : E = 1
    · rw [root, if_pos h, h]
      exact ⟨SupportedOn.one _, by simp⟩
    · have h₂ : ∃ R : Op V q, SupportedOn Z R ∧ Rᴴ * R = E := by
        obtain ⟨R, R', hR, -, -, -, h₃⟩ := OrderCriterion.exists_sqrt (Insertion.posDef_restrict hE hZ)
        refine ⟨embed Z R, supportedOn_embed _ _, ?_⟩
        rw [← embed_conjTranspose, ← map_mul, hR, h₃, embed_restrict hZ]
      rw [root, if_neg h, dif_pos h₂]
      exact h₂.choose_spec
  refine ⟨h₁.1, h₁.2, ?_⟩
  have h₂ := hE.isUnit
  rw [← h₁.2] at h₂
  exact isUnit_of_mul_isUnit_right h₂

/-- **The matrices of one cut**: `K K†` agrees with the reference `S` in relative order, up to `μ`. -/
structure IsCut (Z : Finset V) (K S : Op V q) (μ : ℝ) : Prop where
  supp_K : SupportedOn Z K
  supp_S : SupportedOn Z S
  isUnit_K : IsUnit K
  posDef_S : S.PosDef
  pos : 0 < μ
  low : ((1 - μ : ℝ) : ℂ) • S ≤ K * Kᴴ
  up : K * Kᴴ ≤ ((1 + μ : ℝ) : ℂ) • S

/-- The matrix `Y = √S (1 + b B) √S` of Eq. (31), written as `S + (b / μ) (K K† - S)`. -/
def interp (μ : ℝ) (K S : Op V q) (b : ℝ) : Op V q := S + (b : ℂ) • (((μ⁻¹ : ℝ) : ℂ) • (K * Kᴴ - S))

/-- The effect `K⁻¹ Y K⁻†`. It is an affine function of `b`. -/
def effect (μ : ℝ) (K S : Op V q) (b : ℝ) : Op V q := K⁻¹ * interp μ K S b * (K⁻¹)ᴴ

theorem effect_eq (μ : ℝ) (K S : Op V q) (b : ℝ) : effect μ K S b =
    K⁻¹ * S * (K⁻¹)ᴴ + (b : ℂ) • (K⁻¹ * (((μ⁻¹ : ℝ) : ℂ) • (K * Kᴴ - S)) * (K⁻¹)ᴴ) := by
  rw [effect, interp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul _ (b : ℂ), Matrix.smul_mul (b : ℂ)]

namespace IsCut
variable (h : IsCut Z K S μ)
include h

theorem inv_mul : K⁻¹ * K = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.isUnit_K)

theorem mul_inv : K * K⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit_K)

theorem isUnit_inv : IsUnit K⁻¹ := ⟨⟨K⁻¹, K, h.inv_mul, h.mul_inv⟩, rfl⟩

theorem star_mul_star_inv : Kᴴ * (K⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, h.inv_mul, conjTranspose_one]

theorem interp_bounds (hb : |b| ≤ ζ) :
    ((1 - ζ : ℝ) : ℂ) • S ≤ interp μ K S b ∧ interp μ K S b ≤ ((1 + ζ : ℝ) : ℂ) • S := by
  have hμ : 0 ≤ ((μ⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr h.pos.le)
  have e : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h.pos.ne', Complex.ofReal_one]
  refine Insertion.band_le h.posDef_S.posSemidef ?_ ?_ hb
  · have h₁ := (Matrix.le_iff.mp h.low).smul hμ
    rw [Matrix.le_iff]
    convert h₁ using 1
    rw [smul_sub, smul_sub, smul_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, e, sub_smul,
      one_smul]
    abel
  · have h₁ := (Matrix.le_iff.mp h.up).smul hμ
    rw [Matrix.le_iff]
    convert h₁ using 1
    rw [smul_sub, smul_sub, smul_smul, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, e, add_smul,
      one_smul]
    abel

theorem supp_interp (b : ℝ) : SupportedOn Z (interp μ K S b) :=
  h.supp_S.add ((((h.supp_K.mul h.supp_K.conjTranspose).sub h.supp_S).smul _).smul _)

theorem supp_effect (b : ℝ) : SupportedOn Z (effect μ K S b) :=
  (h.supp_K.inv.mul (h.supp_interp b)).mul h.supp_K.inv.conjTranspose

/-- Before a box is revealed, nothing has been measured. -/
theorem effect_self : effect μ K S μ = 1 := by
  have e : interp μ K S μ = K * Kᴴ := by
    rw [interp, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.pos.ne', Complex.ofReal_one, one_smul,
      add_sub_cancel]
  rw [effect, e]
  calc K⁻¹ * (K * Kᴴ) * (K⁻¹)ᴴ = (K⁻¹ * K) * (Kᴴ * (K⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h.inv_mul, h.star_mul_star_inv, Matrix.one_mul]

theorem posDef_interp (hb : |b| ≤ 1 / 2) : (interp μ K S b).PosDef := by
  have h₁ : (((1 - 1 / 2 : ℝ) : ℂ) • S).PosDef := h.posDef_S.smul (Complex.zero_lt_real.mpr (by norm_num))
  have h₂ := h₁.add_posSemidef (Matrix.le_iff.mp (h.interp_bounds hb).1)
  rwa [add_sub_cancel] at h₂

theorem posDef_effect (hb : |b| ≤ 1 / 2) : (effect μ K S b).PosDef := by
  have h₁ := (h.posDef_interp hb).posSemidef.mul_mul_conjTranspose_same K⁻¹
  exact h₁.posDef_iff_isUnit.mpr ((h.isUnit_inv.mul (h.posDef_interp hb).isUnit).mul h.isUnit_inv.star)

/-- Two effects are comparable. -/
theorem effect_le (hb : |b| ≤ 1 / 2) (hb' : |b'| ≤ 1 / 2) :
    ((1 / 3 : ℝ) : ℂ) • effect μ K S b' ≤ effect μ K S b := by
  have h₁ := (h.interp_bounds hb).1
  have h₂ := (h.interp_bounds hb').2
  have h₃ : ((1 / 3 : ℝ) : ℂ) • interp μ K S b' ≤ interp μ K S b := by
    have h₄ := (Matrix.le_iff.mp h₂).smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 3))
    have h₅ := h₄.add (Matrix.le_iff.mp h₁)
    rw [Matrix.le_iff]
    convert h₅ using 1
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
    norm_num
  have h₄ := Insertion.conj_le_conj h₃ K⁻¹
  rwa [Matrix.mul_smul, Matrix.smul_mul] at h₄

variable [NeZero q]

theorem root_spec (hb : |b| ≤ 1 / 2) : SupportedOn Z (root Z (effect μ K S b)) ∧
    (root Z (effect μ K S b))ᴴ * root Z (effect μ K S b) = effect μ K S b ∧
    IsUnit (root Z (effect μ K S b)) :=
  LocalMeasurement.root_spec (h.posDef_effect hb) (h.supp_effect b)

end IsCut

/-- **The small change `H`** of Eq. (33), as a gate on `Z` with `Y = H S H†`. -/
def congGate (Z : Finset V) (S Y : Op V q) (ζ : ℝ) : Gate V q := by
  classical
  exact if h : ∃ F : Gate V q, F.supp = Z ∧ Y = F.op * S * F.opᴴ ∧ F.size ≤ 2 * ζ then h.choose
    else Gate.ofMulEqOne Z 1 1 (SupportedOn.one _) (one_mul 1)

theorem congGate_supp (Z : Finset V) (S Y : Op V q) (ζ : ℝ) : (congGate Z S Y ζ).supp = Z := by
  rw [congGate]
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

theorem congGate_size (Z : Finset V) (S Y : Op V q) (hζ : 0 ≤ ζ) : (congGate Z S Y ζ).size ≤ 2 * ζ := by
  rw [congGate]
  split_ifs with h
  · exact h.choose_spec.2.2
  · simp only [Gate.size, Gate.ofMulEqOne_op, Gate.ofMulEqOne_inv, sub_self, norm_zero, add_zero]
    linarith

theorem IsCut.congGate_spec [NeZero q] (h : IsCut Z K S μ) (hζ : ζ ≤ 1 / 2) (hb : |b| ≤ ζ) :
    interp μ K S b =
      (congGate Z S (interp μ K S b) ζ).op * S * (congGate Z S (interp μ K S b) ζ).opᴴ := by
  have h₁ := h.interp_bounds hb
  have h₂ : ∃ F : Gate V q, F.supp = Z ∧ interp μ K S b = F.op * S * F.opᴴ ∧ F.size ≤ 2 * ζ :=
    Insertion.exists_gate_congruence h.posDef_S h.supp_S (h.supp_interp b)
      ((abs_nonneg b).trans hb) hζ h₁.1 h₁.2
  rw [congGate, dif_pos h₂]
  exact h₂.choose_spec.2.1

end Position

/-! ### Many positions -/

section Positions
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [DecidableEq I] {Z : I → Finset V}

/-- The product of the Gram matrices. -/
theorem cprod_gram (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {f : I → Op V q}
    (hf : ∀ i, SupportedOn (Z i) (f i)) (J : Finset I) :
    (cprod J f)ᴴ * cprod J f = cprod J fun i => (f i)ᴴ * f i := by
  have hf' : ∀ i, SupportedOn (Z i) (f i)ᴴ := fun i => (hf i).conjTranspose
  rw [conjTranspose_cprod (commute_of_supp hZ hf hf), cprod_mul (commute_of_supp hZ hf' hf')
    (commute_of_supp hZ hf hf) (commute_of_supp hZ hf' hf)]

/-- **A product of affine functions** of random numbers has the mean that the moments give. -/
theorem sum_cprod_affine (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {c : Type*} [Fintype c] {w : c → ℝ}
    {M N : I → Op V q} (hM : ∀ i, SupportedOn (Z i) (M i)) (hN : ∀ i, SupportedOn (Z i) (N i)) {b : c → I → ℝ}
    {b' : I → ℝ} (J : Finset I) : ∀ J₀ : Finset I, Disjoint J J₀ →
      (∀ J' ⊆ J ∪ J₀, ∑ a, w a * ∏ i ∈ J', b a i = ∏ i ∈ J', b' i) →
      ∑ a, ((w a * ∏ i ∈ J₀, b a i : ℝ) : ℂ) • cprod J (fun i => M i + (b a i : ℂ) • N i) =
        ((∏ i ∈ J₀, b' i : ℝ) : ℂ) • cprod J fun i => M i + (b' i : ℂ) • N i := by
  have hF : ∀ t : I → ℝ, ∀ i, SupportedOn (Z i) (M i + (t i : ℂ) • N i) :=
    fun t i => (hM i).add ((hN i).smul _)
  induction J using Finset.induction_on with
  | empty =>
    intro J₀ _ h
    simp only [cprod_empty]
    rw [← sum_smul, ← Complex.ofReal_sum, h J₀ subset_union_right]
  | insert i J hi ih =>
    intro J₀ hd h
    have hd' := disjoint_insert_left.mp hd
    have h₁ := ih J₀ hd'.2 fun J' hJ' => h J' (hJ'.trans (union_subset_union_left (subset_insert i J)))
    have h₂ := ih (insert i J₀) (disjoint_insert_right.mpr ⟨hi, hd'.2⟩) fun J' hJ' => h J' (hJ'.trans (by
      rw [union_insert, insert_union]))
    simp only [prod_insert hd'.1] at h₂
    have key : ∀ t : I → ℝ, cprod (insert i J) (fun i => M i + (t i : ℂ) • N i) =
        M i * cprod J (fun i => M i + (t i : ℂ) • N i) +
          (t i : ℂ) • (N i * cprod J fun i => M i + (t i : ℂ) • N i) := fun t => by
      rw [cprod_insert hi (commute_of_supp hZ (hF t) (hF t)), Matrix.add_mul, Matrix.smul_mul]
    simp only [key]
    calc _ = M i * (∑ a, ((w a * ∏ i ∈ J₀, b a i : ℝ) : ℂ) • cprod J fun i => M i + (b a i : ℂ) • N i) +
          N i * ∑ a,
            ((w a * (b a i * ∏ i ∈ J₀, b a i) : ℝ) : ℂ) • cprod J fun i => M i + (b a i : ℂ) • N i := by
          rw [Matrix.mul_sum, Matrix.mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [smul_add, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
          congr 2
          push_cast
          ring
      _ = _ := by
          rw [h₁, h₂, smul_add, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
          congr 2
          push_cast
          ring

omit [DecidableEq I] in
/-- Lower bounds multiply for operators on disjoint supports. -/
theorem smul_one_le_mul {X Y : Finset V} (hXY : Disjoint X Y) {A B : Op V q} (hA : SupportedOn X A)
    (hB : SupportedOn Y B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : (s : ℂ) • (1 : Op V q) ≤ A)
    (h₂ : (t : ℂ) • (1 : Op V q) ≤ B) : ((s * t : ℝ) : ℂ) • (1 : Op V q) ≤ A * B := by
  have hB' : B.PosSemidef := by
    have h₃ := (PosSemidef.one (n := Word V q) (R := ℂ)).smul (Complex.zero_le_real.mpr ht)
    have h₄ := (Matrix.le_iff.mp h₂).add h₃
    rwa [sub_add_cancel] at h₄
  have h₃ := posSemidef_mul_of_disjoint (Matrix.le_iff.mp h₁) hB' (hA.sub ((SupportedOn.one X).smul _)) hB hXY
  have h₄ := h₃.add ((Matrix.le_iff.mp h₂).smul (Complex.zero_le_real.mpr hs))
  rw [Matrix.le_iff]
  convert h₄ using 1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul, Complex.ofReal_mul]
  abel

theorem pow_smul_one_le_cprod (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {A : I → Op V q}
    (hA : ∀ i, SupportedOn (Z i) (A i)) {t : ℝ} (ht : 0 ≤ t) (J : Finset I)
    (h : ∀ i ∈ J, (t : ℂ) • (1 : Op V q) ≤ A i) : ((t ^ #J : ℝ) : ℂ) • (1 : Op V q) ≤ cprod J A := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    rw [cprod_insert hi (commute_of_supp hZ hA hA), card_insert_of_notMem hi, pow_succ']
    refine smul_one_le_mul (X := Z i) (Y := J.biUnion Z) ((disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hZ i j fun e => hi (e ▸ hj)) (hA i) (supportedOn_cprod fun j hj =>
      (hA j).mono (subset_biUnion_of_mem Z hj)) ht (pow_nonneg ht _) (h i (mem_insert_self i J))
      (ih fun j hj => h j (mem_insert_of_mem hj))

omit [DecidableEq I] in
/-- The congruence by the inverse of a root gives the identity. -/
theorem inv_congr {G E : Op V q} (hG : IsUnit G) (h : Gᴴ * G = E) : (G⁻¹)ᴴ * E * G⁻¹ = 1 := by
  have h₁ := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG)
  have h₂ := congrArg conjTranspose h₁
  rw [conjTranspose_mul, conjTranspose_one] at h₂
  calc (G⁻¹)ᴴ * E * G⁻¹ = ((G⁻¹)ᴴ * Gᴴ) * (G * G⁻¹) := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₁, h₂, Matrix.one_mul]

variable {K S : I → Op V q} {μ : ℝ}

/-- The change of the root at the position `i`, when the number changes from `b'` to `b`. -/
def ratio (μ : ℝ) (Z : I → Finset V) (K S : I → Op V q) (i : I) (b b' : ℝ) : Op V q :=
  root (Z i) (effect μ (K i) (S i) b) * (root (Z i) (effect μ (K i) (S i) b'))⁻¹

variable [NeZero q] (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) (hc : ∀ i, IsCut (Z i) (K i) (S i) μ)
include hc

omit [DecidableEq I] in
theorem supp_ratio {i : I} {b b' : ℝ} (hb : |b| ≤ 1 / 2) (hb' : |b'| ≤ 1 / 2) :
    SupportedOn (Z i) (ratio μ Z K S i b b') :=
  ((hc i).root_spec hb).1.mul ((hc i).root_spec hb').1.inv

omit [DecidableEq I] in
/-- The Gram matrix of a change is a congruence of the new effect. -/
theorem ratio_gram {i : I} {b b' : ℝ} (hb : |b| ≤ 1 / 2) : (ratio μ Z K S i b b')ᴴ * ratio μ Z K S i b b' =
    ((root (Z i) (effect μ (K i) (S i) b'))⁻¹)ᴴ * effect μ (K i) (S i) b *
      (root (Z i) (effect μ (K i) (S i) b'))⁻¹ := by
  rw [ratio, conjTranspose_mul]
  conv_rhs => rw [← ((hc i).root_spec hb).2.1]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem congr_self {i : I} {b : ℝ} (hb : |b| ≤ 1 / 2) : ((root (Z i) (effect μ (K i) (S i) b))⁻¹)ᴴ *
    effect μ (K i) (S i) b * (root (Z i) (effect μ (K i) (S i) b))⁻¹ = 1 :=
  inv_congr ((hc i).root_spec hb).2.2 ((hc i).root_spec hb).2.1

include hZ

/-- **A box step is an isometry.** The moments of the new numbers `b a` are the products of the old numbers
`b'`. -/
theorem sum_box_gram {c : Type*} [Fintype c] {w : c → ℝ} {b : c → I → ℝ} {b' : I → ℝ} (J : Finset I)
    (hb : ∀ a i, |b a i| ≤ 1 / 2) (hb' : ∀ i, |b' i| ≤ 1 / 2)
    (hmom : ∀ J' ⊆ J, ∑ a, w a * ∏ i ∈ J', b a i = ∏ i ∈ J', b' i) :
    ∑ a, (w a : ℂ) • ((cprod J fun i => ratio μ Z K S i (b a i) (b' i))ᴴ *
      cprod J fun i => ratio μ Z K S i (b a i) (b' i)) = 1 := by
  set L : I → Op V q := fun i => (root (Z i) (effect μ (K i) (S i) (b' i)))⁻¹ with hL
  have sL : ∀ i, SupportedOn (Z i) (L i) := fun i => ((hc i).root_spec (hb' i)).1.inv
  have sL' : ∀ i, SupportedOn (Z i) (L i)ᴴ := fun i => (sL i).conjTranspose
  -- the congruence by the old roots
  have e : ∀ t : I → ℝ, cprod J (fun i => (L i)ᴴ * effect μ (K i) (S i) (t i) * L i) =
      cprod J (fun i => (L i)ᴴ) * cprod J (fun i => effect μ (K i) (S i) (t i)) *
        (cprod J fun i => (L i)ᴴ)ᴴ := fun t => by
    rw [← cprod_conj hZ sL' fun i => (hc i).supp_effect (t i)]
    simp only [conjTranspose_conjTranspose]
  have h₁ : ∀ a, (cprod J fun i => ratio μ Z K S i (b a i) (b' i))ᴴ *
      (cprod J fun i => ratio μ Z K S i (b a i) (b' i)) =
        cprod J (fun i => (L i)ᴴ) * cprod J (fun i => effect μ (K i) (S i) (b a i)) *
          (cprod J fun i => (L i)ᴴ)ᴴ := fun a => by
    rw [cprod_gram hZ (fun i => supp_ratio hc (hb a i) (hb' i)), ← e]
    exact cprod_congr fun i _ => ratio_gram hc (hb a i)
  have h₂ : ∑ a, (w a : ℂ) • cprod J (fun i => effect μ (K i) (S i) (b a i)) =
      cprod J fun i => effect μ (K i) (S i) (b' i) := by
    have h₃ := sum_cprod_affine hZ (M := fun i => (K i)⁻¹ * S i * ((K i)⁻¹)ᴴ)
      (N := fun i => (K i)⁻¹ * (((μ⁻¹ : ℝ) : ℂ) • (K i * (K i)ᴴ - S i)) * ((K i)⁻¹)ᴴ)
      (w := w) (b := b) (b' := b')
      (fun i => ((hc i).supp_K.inv.mul (hc i).supp_S).mul (hc i).supp_K.inv.conjTranspose)
      (fun i => ((hc i).supp_K.inv.mul ((((hc i).supp_K.mul (hc i).supp_K.conjTranspose).sub
        (hc i).supp_S).smul _)).mul (hc i).supp_K.inv.conjTranspose) J ∅ (disjoint_empty_right J)
      (by rw [union_empty]; exact hmom)
    simpa only [prod_empty, mul_one, Complex.ofReal_one, one_smul, ← effect_eq] using h₃
  calc _ = cprod J (fun i => (L i)ᴴ) * (∑ a, (w a : ℂ) • cprod J (fun i => effect μ (K i) (S i) (b a i))) *
        (cprod J fun i => (L i)ᴴ)ᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 := by
        rw [h₂, ← e, cprod_congr (g := fun _ => 1) fun i _ => congr_self hc (hb' i), cprod_one]

/-- The outcomes of a box step are bounded below. -/
theorem box_gram_ge {b b' : I → ℝ} (J : Finset I) (hb : ∀ i, |b i| ≤ 1 / 2) (hb' : ∀ i, |b' i| ≤ 1 / 2) :
    (((1 / 3 : ℝ) ^ #J : ℝ) : ℂ) • (1 : Op V q) ≤
      (cprod J fun i => ratio μ Z K S i (b i) (b' i))ᴴ * cprod J fun i => ratio μ Z K S i (b i) (b' i) := by
  have hs : ∀ i, SupportedOn (Z i) (ratio μ Z K S i (b i) (b' i)) := fun i => supp_ratio hc (hb i) (hb' i)
  rw [cprod_gram hZ hs]
  refine pow_smul_one_le_cprod hZ (fun i => (hs i).conjTranspose.mul (hs i)) (by norm_num) J fun i _ => ?_
  rw [ratio_gram hc (hb i)]
  have h₁ := Insertion.conj_le_conj ((hc i).effect_le (hb i) (hb' i))
    ((root (Z i) (effect μ (K i) (S i) (b' i)))⁻¹)ᴴ
  rw [conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, congr_self hc (hb' i)] at h₁
  exact h₁

end Positions

open BranchVector (pair both mem_both secondOn replace)

/-! ### The registers of the opened disks -/

theorem pair_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
    {ι ι' κ : V ↪ W} {Z : Finset V} (h : ∀ x ∈ Z, ι x = ι' x) :
    both ι κ Z = both ι' κ Z ∧ (pair ι κ Z : Op W q) = pair ι' κ Z := by
  have h₁ : both ι κ Z = both ι' κ Z := by
    ext y
    rw [mem_both, mem_both]
    exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]
  refine ⟨h₁, ?_⟩
  ext i j
  rw [BranchVector.pair_apply, BranchVector.pair_apply, h₁]
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x hx => ?_) rfl rfl
  rw [h x hx]

section Registers
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {U U' R A A' Z : Finset (Site L)}

/-- The register `j` of every site. -/
def reg (j : Fin 3) : Site L ↪ Reg L := ⟨fun x => (x, j), fun _ _ h => (Prod.ext_iff.mp h).1⟩

omit [NeZero L] in
theorem reg_eq {i j : Fin 3} {x y : Site L} : reg i x = (y, j) ↔ x = y ∧ i = j := Prod.ext_iff

omit [NeZero L] in
theorem reg_ne {i j : Fin 3} (h : i ≠ j) (x y : Site L) : reg i x ≠ reg j y := fun e => h (reg_eq.mp e).2

theorem fin_three (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

omit [NeZero L] in
theorem secondOn_mem {x : Site L} (h : x ∈ U) : secondOn U x = reg 1 x := Prod.ext rfl (if_pos h)

omit [NeZero L] in
theorem secondOn_notMem {x : Site L} (h : x ∉ U) : secondOn U x = reg 0 x := Prod.ext rfl (if_neg h)

/-- **The opened disks as an operator on the registers**: pairs in the registers `1` and `2`, and the adjoint
of the amplitude `X` on the columns. -/
def diskRep (U : Finset (Site L)) (X : Op (Site L) q) : Op (Reg L) q :=
  extendOp (secondOn U) Xᴴ * pair (reg 1) (reg 2) U

/-- **The adjoint of the replacement** starts from the letters on the copy and zeros elsewhere. -/
theorem replace_star (hUR : U ⊆ R) {M : Op (Site L) q} (hM : SupportedOn (R \ U)ᶜ M) :
    (replace U R M)ᴴ = diskRep U M * addWord (reg 0) 0 := by
  ext u w
  rw [diskRep, mul_addWord, submatrix_apply, id, BranchVector.mul_pair_apply (reg_ne (by decide)),
    conjTranspose_apply, replace, of_apply]
  set f : Word (Reg L) q := fillWord (reg 0) 0 w with hf
  have f0 : ∀ x, f (x, 0) = w x := fun x => fillWord_apply (reg 0) 0 w x
  have f1 : ∀ x (j : Fin 3), j ≠ 0 → f (x, j) = 0 := fun x j hj => fillWord_off (reg 0) 0 w fun y e =>
    hj (reg_eq.mp e).2.symm
  rw [if_pos fun y hy => by
    obtain ⟨x, -, rfl | rfl⟩ := mem_both.mp hy
    · exact f1 x 1 (by decide)
    · exact f1 x 2 (by decide)]
  -- only one term of the sum contributes
  have hr : ∀ {x : Site L}, ((x, 2) : Reg L) ∉ univ.map (secondOn U) := fun {x} h => by
    obtain ⟨y, -, e⟩ := mem_map.mp h
    by_cases hy : y ∈ U
    · rw [secondOn_mem hy] at e; exact absurd (reg_eq.mp e).2 (by decide)
    · rw [secondOn_notMem hy] at e; exact absurd (reg_eq.mp e).2 (by decide)
  have tw : ∀ (t : U → Fin q) (x : U), BranchVector.twice (reg 1) (reg 2) U t f ((x : Site L), 1) = t x ∧
      BranchVector.twice (reg 1) (reg 2) U t f ((x : Site L), 2) = t x := fun t x =>
    BranchVector.twice_mem (ι := reg 1) (κ := reg 2) (reg_ne (by decide)) t f x
  have tw' : ∀ (t : U → Fin q) (y : Reg L), y ∉ both (reg 1) (reg 2) U →
      BranchVector.twice (reg 1) (reg 2) U t f y = f y := fun t y hy => BranchVector.twice_notMem t f hy
  have hb0 : ∀ x : Site L, ((x, 0) : Reg L) ∉ both (reg 1) (reg 2) U := fun x h => by
    obtain ⟨y, -, e | e⟩ := mem_both.mp h
    · exact absurd (reg_eq.mp e).2 (by decide)
    · exact absurd (reg_eq.mp e).2 (by decide)
  have hb1 : ∀ {x : Site L} (j : Fin 3), x ∉ U → ((x, j) : Reg L) ∉ both (reg 1) (reg 2) U :=
    fun {x} j hx h => by
      obtain ⟨y, hy, e | e⟩ := mem_both.mp h
      · exact hx ((reg_eq.mp e).1 ▸ hy)
      · exact hx ((reg_eq.mp e).1 ▸ hy)
  rw [sum_eq_single (fun x : U => u ((x : Site L), 2))]
  rotate_left
  · intro t _ ht
    rw [extendOp_apply, if_neg]
    refine fun h => ht (funext fun x => ?_)
    rw [h _ hr, (tw t x).2]
  · exact fun h => absurd (mem_univ _) h
  set t : U → Fin q := fun x => u ((x : Site L), 2) with ht
  rw [extendOp_apply]
  have h₁ : AgreeOff (univ.map (secondOn U)) u (BranchVector.twice (reg 1) (reg 2) U t f) ↔
      (∀ x ∉ U, u (x, 1) = 0 ∧ u (x, 2) = 0) ∧ ∀ x ∈ U, w x = u (x, 0) := by
    constructor
    · refine fun h => ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · rw [h (x, 1) fun h' => ?_, tw' t _ (hb1 1 hx), f1 x 1 (by decide)]
        obtain ⟨y, -, e⟩ := mem_map.mp h'
        by_cases hy : y ∈ U
        · rw [secondOn_mem hy] at e; exact hx ((reg_eq.mp e).1 ▸ hy)
        · rw [secondOn_notMem hy] at e; exact absurd (reg_eq.mp e).2 (by decide)
      · rw [h (x, 2) hr, tw' t _ (hb1 2 hx), f1 x 2 (by decide)]
      · rw [h (x, 0) fun h' => ?_, tw' t _ (hb0 x), f0]
        obtain ⟨y, -, e⟩ := mem_map.mp h'
        by_cases hy : y ∈ U
        · rw [secondOn_mem hy] at e; exact absurd (reg_eq.mp e).2 (by decide)
        · rw [secondOn_notMem hy] at e; exact hy ((reg_eq.mp e).1 ▸ hx)
    · rintro ⟨h₂, h₃⟩ ⟨x, j⟩ hy
      by_cases hx : x ∈ U
      · rcases fin_three j with rfl | rfl | rfl
        · rw [tw' t _ (hb0 x), f0]
          exact (h₃ x hx).symm
        · exact absurd (mem_map.mpr ⟨x, mem_univ x, secondOn_mem hx⟩) hy
        · exact (tw t ⟨x, hx⟩).2.symm
      · rcases fin_three j with rfl | rfl | rfl
        · exact absurd (mem_map.mpr ⟨x, mem_univ x, secondOn_notMem hx⟩) hy
        · rw [tw' t _ (hb1 1 hx)]
          exact (h₂ x hx).1.trans (f1 x 1 (by decide)).symm
        · rw [tw' t _ (hb1 2 hx)]
          exact (h₂ x hx).2.trans (f1 x 2 (by decide)).symm
  have e₁ : ∀ x, BranchVector.twice (reg 1) (reg 2) U t f (secondOn U x) = if x ∈ U then u (x, 2) else w x :=
    fun x => by
      by_cases hx : x ∈ U
      · rw [if_pos hx, secondOn_mem hx]; exact (tw t ⟨x, hx⟩).1
      · rw [if_neg hx, secondOn_notMem hx]; exact (tw' t _ (hb0 x)).trans (f0 x)
  have e₂ : ∀ x, u (secondOn U x) = if x ∈ U then u (x, 1) else u (x, 0) := fun x => by
    by_cases hx : x ∈ U
    · rw [if_pos hx, secondOn_mem hx]; rfl
    · rw [if_neg hx, secondOn_notMem hx]; rfl
  simp only [h₁, conjTranspose_apply, e₁, e₂]
  have hs : ∀ {x}, x ∉ (R \ U)ᶜ ↔ x ∈ R ∧ x ∉ U := fun {x} => by rw [mem_compl, not_not, mem_sdiff]
  by_cases h₂ : ∀ x ∉ U, u (x, 1) = 0 ∧ u (x, 2) = 0
  swap
  · rw [if_neg fun h => h₂ h.2, if_neg fun h => h₂ h.1, star_zero]
  by_cases h₃ : ∀ x ∈ R, w x = u (x, 0)
  · rw [if_pos ⟨h₃, h₂⟩, if_pos ⟨h₂, fun x hx => h₃ x (hUR hx)⟩]
    congr 1
    refine hM.same _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hR, hU⟩ := hs.mp hx
      rw [if_neg hU, if_neg hU, if_pos hR, if_pos hR]
    · obtain ⟨hR, hU⟩ := hs.mp hx
      rw [if_neg hU, if_neg hU]; exact h₃ x hR
    · by_cases hU : x ∈ U
      · rw [if_pos hU, if_pos hU]
      · rw [if_neg hU, if_neg hU, if_neg fun hR => hs.mpr ⟨hR, hU⟩ hx]
    · by_cases hU : x ∈ U
      · rw [if_pos hU, if_pos hU]
      · rw [if_neg hU, if_neg hU, if_neg fun hR => hs.mpr ⟨hR, hU⟩ hx]
  · rw [if_neg fun h => h₃ h.1, star_zero]
    split_ifs with h₄
    · push Not at h₃
      obtain ⟨x, hR, hx⟩ := h₃
      have hU : x ∉ U := fun hU => hx (h₄.2 x hU)
      rw [hM.zero, star_zero]
      refine fun h => hx ?_
      have := h x (hs.mpr ⟨hR, hU⟩)
      dsimp only at this
      rwa [if_neg hU, if_neg hU] at this
    · rfl

omit [NeZero L] [NeZero q] in
theorem mem_map_secondOn {x : Site L} {j : Fin 3} (h : (x, j) ∈ A.map (secondOn U)) :
    x ∈ A ∧ (x ∈ U ∧ j = 1 ∨ x ∉ U ∧ j = 0) := by
  obtain ⟨y, hy, e⟩ := mem_map.mp h
  by_cases hU : y ∈ U
  · rw [secondOn_mem hU] at e
    obtain ⟨rfl, rfl⟩ := reg_eq.mp e
    exact ⟨hy, Or.inl ⟨hU, rfl⟩⟩
  · rw [secondOn_notMem hU] at e
    obtain ⟨rfl, rfl⟩ := reg_eq.mp e
    exact ⟨hy, Or.inr ⟨hU, rfl⟩⟩

omit [NeZero q] in
theorem mem_both_reg {x : Site L} {j : Fin 3} : (x, j) ∈ both (reg 1) (reg 2) U ↔ x ∈ U ∧ j ≠ 0 := by
  rw [mem_both]
  constructor
  · rintro ⟨y, hy, e | e⟩
    · obtain ⟨rfl, rfl⟩ := reg_eq.mp e; exact ⟨hy, by decide⟩
    · obtain ⟨rfl, rfl⟩ := reg_eq.mp e; exact ⟨hy, by decide⟩
  · rintro ⟨hx, hj⟩
    rcases fin_three j with rfl | rfl | rfl
    · exact absurd rfl hj
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr rfl⟩

omit [NeZero L] [NeZero q] in
theorem mem_map_reg {x : Site L} {i j : Fin 3} : (x, j) ∈ A.map (reg i) ↔ x ∈ A ∧ i = j := by
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨rfl, rfl⟩ := reg_eq.mp e
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Where the opened disks act. -/
theorem supportedOn_diskRep {X : Op (Site L) q} (hX : SupportedOn A X) :
    SupportedOn (A.map (secondOn U) ∪ both (reg 1) (reg 2) U) (diskRep U X) :=
  ((supportedOn_extendOp _ hX.conjTranspose).mono subset_union_left).mul
    (BranchVector.supportedOn_pair.mono subset_union_right)

/-- An operator on the copy commutes with opened disks elsewhere. -/
theorem copy_mul_diskRep (hU : U ⊆ A) {X F : Op (Site L) q} (hX : SupportedOn A X) (hF : SupportedOn Z F)
    (h : Disjoint Z A) : extendOp (reg 0) F * diskRep U X = diskRep U X * extendOp (reg 0) F := by
  refine (supportedOn_extendOp (reg 0) hF).mul_comm (supportedOn_diskRep hX) (disjoint_left.mpr ?_)
  rintro ⟨x, j⟩ h₁ h₂
  have hx := (mem_map_reg.mp h₁).1
  rcases mem_union.mp h₂ with h₂ | h₂
  · exact disjoint_left.mp h hx (mem_map_secondOn h₂).1
  · exact disjoint_left.mp h hx (hU (mem_both_reg.mp h₂).1)

/-- **One more opened disk.** -/
theorem diskRep_union (hU : U ⊆ A) (hU' : U' ⊆ A') (hA : Disjoint A A') {X X' : Op (Site L) q}
    (hX : SupportedOn A X) (hX' : SupportedOn A' X') :
    diskRep (U ∪ U') (X * X') = diskRep U X * diskRep U' X' := by
  have e : (extendOp (secondOn (U ∪ U')) Xᴴ : Op (Reg L) q) = extendOp (secondOn U) Xᴴ :=
    BranchVector.extendOp_congr (fun x hx => by
      have h₁ : x ∉ U' := fun h => disjoint_left.mp hA hx (hU' h)
      by_cases h₂ : x ∈ U
      · rw [secondOn_mem h₂, secondOn_mem (mem_union_left _ h₂)]
      · rw [secondOn_notMem h₂, secondOn_notMem fun h => (mem_union.mp h).elim h₂ h₁]) hX.conjTranspose
  have e' : (extendOp (secondOn (U ∪ U')) X'ᴴ : Op (Reg L) q) = extendOp (secondOn U') X'ᴴ :=
    BranchVector.extendOp_congr (fun x hx => by
      have h₁ : x ∉ U := fun h => disjoint_left.mp hA (hU h) hx
      by_cases h₂ : x ∈ U'
      · rw [secondOn_mem h₂, secondOn_mem (mem_union_right _ h₂)]
      · rw [secondOn_notMem h₂, secondOn_notMem fun h => (mem_union.mp h).elim h₁ h₂]) hX'.conjTranspose
  have c : (extendOp (secondOn U') X'ᴴ : Op (Reg L) q) * pair (reg 1) (reg 2) U =
      pair (reg 1) (reg 2) U * extendOp (secondOn U') X'ᴴ := by
    refine (supportedOn_extendOp _ hX'.conjTranspose).mul_comm BranchVector.supportedOn_pair
      (disjoint_left.mpr ?_)
    rintro ⟨x, j⟩ h₁ h₂
    exact disjoint_left.mp hA (hU (mem_both_reg.mp h₂).1) (mem_map_secondOn h₁).1
  rw [diskRep, diskRep, diskRep, hX.mul_comm hX' hA, conjTranspose_mul, map_mul, e, e',
    BranchVector.pair_union (reg_ne (by decide)) (hA.mono hU hU')]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (extendOp (secondOn U') X'ᴴ), c, Matrix.mul_assoc]

/-- No opened disk. -/
theorem diskRep_empty : diskRep (∅ : Finset (Site L)) (1 : Op (Site L) q) = 1 := by
  have h : (pair (reg 1) (reg 2) (∅ : Finset (Site L)) : Op (Reg L) q) = 1 := by
    ext i j
    rw [BranchVector.pair_apply, one_apply]
    refine if_congr ⟨fun h => funext fun y => h.1 y (by simp [both]), ?_⟩ rfl rfl
    rintro rfl
    exact ⟨fun _ _ => rfl, by simp [both], by simp⟩
  rw [diskRep, h, conjTranspose_one, map_one, Matrix.one_mul]

/-- **The Gram matrix of an opened disk** is the outside weight, on the copy. -/
theorem diskRep_gram {X : Op (Site L) q} (h : SupportedOn Uᶜ (Transport.ptrace U (X * Xᴴ))) :
    (diskRep U X)ᴴ * diskRep U X =
      extendOp (reg 0) (Transport.ptrace U (X * Xᴴ)) * blankProj (both (reg 1) (reg 2) U) := by
  have hne : ∀ x y : Site L, secondOn U x ≠ reg 2 y := fun x y e => by
    by_cases hx : x ∈ U
    · rw [secondOn_mem hx] at e; exact reg_ne (by decide) x y e
    · rw [secondOn_notMem hx] at e; exact reg_ne (by decide) x y e
  obtain ⟨h₁, h₂⟩ := pair_congr (q := q) (ι := secondOn U) (ι' := reg 1) (κ := reg 2) (Z := U)
    fun x hx => secondOn_mem hx
  have h₃ := BranchVector.pair_gram (ι := secondOn U) (κ := reg 2) (Z := U) hne (X * Xᴴ)
  rw [h₁, h₂] at h₃
  have h₄ : (extendOp (secondOn U) (Transport.ptrace U (X * Xᴴ)) : Op (Reg L) q) =
      extendOp (reg 0) (Transport.ptrace U (X * Xᴴ)) :=
    BranchVector.extendOp_congr (fun x hx => secondOn_notMem (mem_compl.mp hx)) h
  rw [h₄] at h₃
  rw [diskRep, conjTranspose_mul, ← extendOp_star, conjTranspose_conjTranspose]
  refine Eq.trans ?_ h₃
  rw [map_mul]
  simp only [Matrix.mul_assoc]

end Registers

/-! ### The refinement of one position -/

section Refine
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {K S : Op V q} {μ b ζ : ℝ}

/-- **The refinement** of a good position after the boxes, `H† K⁻† G⁻¹`. The components `C_α†` stand on the
left of it. -/
def refineOp (Z : Finset V) (K S : Op V q) (μ ζ b : ℝ) : Op V q :=
  (congGate Z S (interp μ K S b) ζ).opᴴ * (K⁻¹)ᴴ * (root Z (effect μ K S b))⁻¹

variable [NeZero q]

theorem IsCut.supp_refineOp (h : IsCut Z K S μ) (hζ : ζ ≤ 1 / 2) (hb : |b| ≤ ζ) :
    SupportedOn Z (refineOp Z K S μ ζ b) := by
  have h₁ := (congGate Z S (interp μ K S b) ζ).supp_op
  rw [congGate_supp] at h₁
  exact (h₁.conjTranspose.mul h.supp_K.inv.conjTranspose).mul (h.root_spec (hb.trans hζ)).1.inv

/-- The refinement undoes the root. -/
theorem IsCut.refineOp_mul_root (h : IsCut Z K S μ) (hζ : ζ ≤ 1 / 2) (hb : |b| ≤ ζ) :
    refineOp Z K S μ ζ b * root Z (effect μ K S b) =
      (congGate Z S (interp μ K S b) ζ).opᴴ * (K⁻¹)ᴴ := by
  have h₁ := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (h.root_spec (hb.trans hζ)).2.2)
  rw [refineOp, Matrix.mul_assoc _ _ (root Z (effect μ K S b)), h₁, Matrix.mul_one]

/-- **The refinement is isometric** if the terms have the sum `S`. -/
theorem IsCut.refineOp_gram (h : IsCut Z K S μ) (hζ : ζ ≤ 1 / 2) (hb : |b| ≤ ζ) :
    (refineOp Z K S μ ζ b)ᴴ * S * refineOp Z K S μ ζ b = 1 := by
  have h₁ := inv_congr (h.root_spec (hb.trans hζ)).2.2 (h.root_spec (hb.trans hζ)).2.1
  rw [← h₁]
  have h₂ := h.congGate_spec hζ hb
  set F := (congGate Z S (interp μ K S b) ζ).op with hF
  have e : effect μ K S b = K⁻¹ * (F * S * Fᴴ) * (K⁻¹)ᴴ := by rw [effect, ← h₂]
  rw [refineOp, ← hF]
  generalize (root Z (effect μ K S b))⁻¹ = G
  rw [e]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Refine

/-! ### Duplicated letters -/

section Dup
variable {α β : Type*} [Fintype α] [Fintype β] {s : α → β}

open Classical in
/-- The part of the weight of a letter that belongs to one of its copies. -/
def dup (s : α → β) (a : α) : ℝ := (#{a' | s a' = s a} : ℝ)⁻¹

omit [Fintype β] in
theorem dup_pos (s : α → β) (a : α) : 0 < dup s a :=
  inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨a, by simp⟩))

omit [Fintype β] in
theorem dup_ge (s : α → β) (a : α) : (Fintype.card α : ℝ)⁻¹ ≤ dup s a := by
  refine inv_anti₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨a, by simp⟩)) (Nat.cast_le.mpr ?_)
  exact card_le_univ _

/-- The copies of a letter share its weight. -/
theorem sum_dup {M : Type*} [AddCommGroup M] [Module ℂ M] (hs : Function.Surjective s) (f : β → M) :
    ∑ a, (dup s a : ℂ) • f (s a) = ∑ x, f x := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := s) (t := univ) fun a _ => mem_univ _]
  refine sum_congr rfl fun x _ => ?_
  have h₁ : ∀ a ∈ ({a | s a = x} : Finset α), (dup s a : ℂ) • f (s a) =
      (((#{a | s a = x} : ℝ)⁻¹ : ℝ) : ℂ) • f x := fun a ha => by
    obtain rfl := (mem_filter_univ a).mp ha
    rw [dup]
  obtain ⟨a, rfl⟩ := hs x
  have h₂ : (#{a' | s a' = s a} : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨a, by simp⟩).ne'
  rw [sum_congr rfl h₁, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_inv_cancel₀ h₂, one_smul]

/-- Words of digits represent every small alphabet. -/
theorem exists_letters {q k : ℕ} (hq : 2 ≤ q) [Nonempty β] (h : Fintype.card β ≤ k) :
    ∃ s : (Fin k → Fin q) → β, Function.Surjective s := by
  have h₁ : Fintype.card β ≤ Fintype.card (Fin k → Fin q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact h.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq k))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h₁
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

end Dup

/-! ### Gram matrices on the registers -/

section Grams
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem extendOp_mono (e : V ↪ W) {A B : Op V q} (h : A ≤ B) : (extendOp e A : Op W q) ≤ extendOp e B := by
  obtain ⟨C, hC⟩ := exists_factor (Matrix.le_iff.mp h)
  rw [Matrix.le_iff, ← map_sub, hC, map_mul, extendOp_star]
  exact posSemidef_conjTranspose_mul_self _

theorem sqrt_smul_gram {w : ℝ} (hw : 0 ≤ w) {n m : Type*} [Fintype n] (A : Matrix n m ℂ) :
    (((√w : ℝ) : ℂ) • A)ᴴ * (((√w : ℝ) : ℂ) • A) = (w : ℂ) • (Aᴴ * A) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hw]

omit [NeZero q] in
theorem extendOp_gram (e : V ↪ W) (A : Op V q) :
    (extendOp e A : Op W q)ᴴ * extendOp e A = extendOp e (Aᴴ * A) := by rw [← extendOp_star, map_mul]

omit [DecidableEq V] [NeZero q] in
theorem smul_one_mono {s t : ℝ} (h : s ≤ t) : (s : ℂ) • (1 : Op V q) ≤ (t : ℂ) • 1 := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h))

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem smul_mono {t : ℝ} (ht : 0 ≤ t) {A B : Op V q} (h : A ≤ B) : (t : ℂ) • A ≤ (t : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (Complex.zero_le_real.mpr ht)

theorem blankProj_empty : (blankProj (∅ : Finset W) : Op W q) = 1 := by
  rw [blankProj, letterProj, ← diagonal_one]
  congr 1
  funext i
  exact if_pos fun x hx => absurd hx (notMem_empty x)

variable {L : ℕ} [NeZero L] {U Z : Finset (Site L)} {X F : Op (Site L) q}

/-- The registers of an opened disk do not meet the copy. -/
theorem blank_comm (F : Op (Site L) q) :
    (blankProj (both (reg 1) (reg 2) U) : Op (Reg L) q) * extendOp (reg 0) F =
      extendOp (reg 0) F * blankProj (both (reg 1) (reg 2) U) := by
  refine (supportedOn_blankProj _).mul_comm (supportedOn_extendOp (reg 0) (SupportedOn.univ F))
    (disjoint_left.mpr ?_)
  rintro ⟨x, j⟩ h₁ h₂
  exact (mem_both_reg.mp h₁).2 (mem_map_reg.mp h₂).2.symm

theorem gram_aux {n : Type*} [Fintype n] {P R A T : Matrix n n ℂ} (h₁ : Pᴴ = P) (h₂ : P * P = P)
    (h₃ : Rᴴ * R = T * P) (c₁ : P * A = A * P) (c₂ : P * Aᴴ = Aᴴ * P) (c₃ : P * T = T * P) :
    (R * A * P)ᴴ * (R * A * P) = Aᴴ * T * A * P := by
  calc (R * A * P)ᴴ * (R * A * P) = P * Aᴴ * (Rᴴ * R) * (A * P) := by
        rw [conjTranspose_mul, conjTranspose_mul, h₁]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * (P * T) * (P * A) * P := by rw [h₃, c₂]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * T * (P * P) * A * P := by rw [c₃]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * T * (P * A) * P := by rw [h₂]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * T * A * (P * P) := by rw [c₁]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂]

/-- **The Gram matrix of a disk step.** -/
theorem disk_gram (h : SupportedOn Uᶜ (Transport.ptrace U (X * Xᴴ))) {w : ℝ} (hw : 0 ≤ w) :
    ((((√w : ℝ) : ℂ) • (diskRep U X * extendOp (reg 0) F)) * blankProj (both (reg 1) (reg 2) U))ᴴ *
      ((((√w : ℝ) : ℂ) • (diskRep U X * extendOp (reg 0) F)) * blankProj (both (reg 1) (reg 2) U)) =
    extendOp (reg 0) ((w : ℂ) • (Fᴴ * Transport.ptrace U (X * Xᴴ) * F)) *
      blankProj (both (reg 1) (reg 2) U) := by
  rw [Matrix.smul_mul, sqrt_smul_gram hw, map_smul, Matrix.smul_mul, gram_aux (blankProj_conjTranspose _)
    (blankProj_mul_self _) (diskRep_gram h) (blank_comm F) (by rw [← extendOp_star]; exact blank_comm Fᴴ)
    (blank_comm _), ← extendOp_star, ← map_mul, ← map_mul]

/-- A lower bound on the copy gives a lower bound on the registers. -/
theorem extendOp_mul_blank_mono {A B : Op (Site L) q} (h : A ≤ B) :
    extendOp (reg 0) A * (blankProj (both (reg 1) (reg 2) U) : Op (Reg L) q) ≤
      extendOp (reg 0) B * blankProj (both (reg 1) (reg 2) U) := by
  have key : ∀ A : Op (Site L) q, extendOp (reg 0) A * (blankProj (both (reg 1) (reg 2) U) : Op (Reg L) q) =
      blankProj (both (reg 1) (reg 2) U) * extendOp (reg 0) A * (blankProj (both (reg 1) (reg 2) U))ᴴ := by
    intro A
    rw [blankProj_conjTranspose, blank_comm, Matrix.mul_assoc, blankProj_mul_self]
  rw [key, key]
  exact Insertion.conj_le_conj (extendOp_mono _ h) _

end Grams

/-! ### Two moves in products over positions -/

section Moves
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [DecidableEq I] {Z : I → Finset V}

/-- One position changes from the first product to the second one. -/
theorem cprod_move (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {f g : I → Op V q}
    (hf : ∀ i, SupportedOn (Z i) (f i)) (hg : ∀ i, SupportedOn (Z i) (g i)) {s t : Finset I} {i : I}
    (hi : i ∈ s) (hit : i ∉ t) {x : Op V q} (h : x * f i = g i) :
    x * (cprod s f * cprod t g) = cprod (s.erase i) f * cprod (insert i t) g := by
  have h₁ : cprod s f = f i * cprod (s.erase i) f := by
    conv_lhs => rw [← insert_erase hi]
    exact cprod_insert (notMem_erase i s) (commute_of_supp hZ hf hf)
  have h₂ : Commute (g i) (cprod (s.erase i) f) := commute_cprod fun j hj =>
    commute_of_supp hZ hg hf i j (ne_of_mem_erase hj).symm
  rw [h₁, cprod_insert hit (commute_of_supp hZ hg hg)]
  calc x * (f i * cprod (s.erase i) f * cprod t g) = x * f i * cprod (s.erase i) f * cprod t g := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, h₂.eq]; simp only [Matrix.mul_assoc]

variable [NeZero q] {K S : I → Op V q} {μ : ℝ}

/-- **The boxes telescope.** The step of a box changes the roots at its positions from the old numbers to the
new ones. -/
theorem ratio_mul_roots (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) (hc : ∀ i, IsCut (Z i) (K i) (S i) μ)
    {b b' : I → ℝ} (hb : ∀ i, |b i| ≤ 1 / 2) (hb' : ∀ i, |b' i| ≤ 1 / 2) {J s : Finset I} (hJ : J ⊆ s)
    (h : ∀ i ∈ s, i ∉ J → b i = b' i) :
    cprod J (fun i => ratio μ Z K S i (b i) (b' i)) *
        cprod s (fun i => root (Z i) (effect μ (K i) (S i) (b' i))) =
      cprod s fun i => root (Z i) (effect μ (K i) (S i) (b i)) := by
  have hr := fun i => ((hc i).root_spec (hb i)).1
  have hr' := fun i => ((hc i).root_spec (hb' i)).1
  have hs : s = J ∪ s \ J := (union_sdiff_of_subset hJ).symm
  have e : ∀ {f : I → Op V q}, (∀ i, SupportedOn (Z i) (f i)) → cprod s f = cprod J f * cprod (s \ J) f :=
    fun {f} hf => by
      conv_lhs => rw [hs]
      exact cprod_union disjoint_sdiff (commute_of_supp hZ hf hf)
  rw [e hr, e hr', ← Matrix.mul_assoc, ← cprod_mul (commute_of_supp hZ (fun i => supp_ratio hc (hb i) (hb' i))
    fun i => supp_ratio hc (hb i) (hb' i)) (commute_of_supp hZ hr' hr')
    (commute_of_supp hZ (fun i => supp_ratio hc (hb i) (hb' i)) hr')]
  congr 1
  · refine cprod_congr fun i _ => ?_
    have h₁ := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ((hc i).root_spec (hb' i)).2.2)
    rw [ratio, Matrix.mul_assoc, h₁, Matrix.mul_one]
  · refine cprod_congr fun i hi => ?_
    rw [h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]

end Moves

/-- The value at a position depends only on the revealed boxes that contain it. -/
theorem value_set_congr {n : ℕ} {I : Type*} [DecidableEq I] {pos : I → Vtx n} {N : ℕ} {p : Fin N → ℝ}
    {lam : ℝ} {D : ℕ} (C : BoxChoices pos p lam D) {R R' : Finset (Vtx n)} {i : I}
    (h : ∀ v, i ∈ C.members v → (v ∈ R ↔ v ∈ R')) (ω : Vtx n → Fin N) : C.value R ω i = C.value R' ω i := by
  have e : ({v ∈ R | i ∈ C.members v} : Finset (Vtx n)) = {v ∈ R' | i ∈ C.members v} := by
    ext v
    simp only [mem_filter]
    exact and_congr_left fun hv => h v hv
  rw [BoxChoices.value, BoxChoices.value, e]

end LocalMeasurement

end LocalExpectations
