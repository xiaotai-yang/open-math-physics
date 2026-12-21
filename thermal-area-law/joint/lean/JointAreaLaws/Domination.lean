import JointAreaLaws.Information

/-!
Order comparison from a factorization. We prove the Schur complement estimate
by projecting off the row space of the normalized first factor. This avoids
maximization over unit vectors and does not assume commuting with X.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix CkgGap Real Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem contraction_square (A : Matrix m n ℂ) (B : Matrix n m ℂ)
    (ha : A * Aᴴ = 1) : (A * B)ᴴ * (A * B) ≤ Bᴴ * B := by
  let P := 1 - Aᴴ * A
  have pe : Pᴴ * P = P := by
    unfold P
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub (Aᴴ * A), Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc Aᴴ A (Aᴴ * A), ← Matrix.mul_assoc A Aᴴ, ha, Matrix.one_mul, sub_self, sub_zero]
  have h := posSemidef_conjTranspose_mul_self (P * B)
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ Pᴴ P, pe] at h
  rw [Matrix.le_iff, conjTranspose_mul]
  simpa only [P, Matrix.mul_sub, Matrix.sub_mul, mul_one, Matrix.one_mul, Matrix.mul_assoc] using h

theorem pd_square {X : Op m} (hx : X.PosDef) : (X * X).PosDef := by
  simpa only [hx.1.eq] using
    PosDef.conjTranspose_mul_self X (mulVec_injective_of_isUnit hx.isUnit)

theorem sqrt_square {X : Op m} (hx : X.PosDef) :
    hermFn (pd_square hx).1 sqrt = X :=
  posSemidef_sqrt_unique hx.posSemidef
    (hermFn_posSemidef _ fun _ => sqrt_nonneg _)
    (hermFn_sqrt_sq (pd_square hx).posSemidef)

theorem square_order {X Y : Op m} (hx : X.PosDef) (hy : Y.PosDef) (h : X * X ≤ Y * Y) :
    X ≤ Y := by
  simpa only [sqrt_square hx, sqrt_square hy] using
    op_monotone_sqrt_posDef (pd_square hx) (pd_square hy) h

theorem pd_root {X : Op m} (h : X.PosDef) : (hermFn h.1 sqrt).PosDef :=
  hermFn_posDef _ (fun i => sqrt_pos.mpr (h.eigenvalues_pos i))

omit [DecidableEq m] in
theorem pd_of_lift_left [Nonempty n] {P : Op m}
    (h : (matKron P (1 : Op n)).PosDef) : P.PosDef := by
  have hp := posDef_matPtrace2 h
  rw [matPtrace2_matKron, trace_one] at hp
  have ht := posDef_smul_real hp (inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := n)) :
    (0 : ℝ) < Fintype.card n))
  simpa [smul_smul, Fintype.card_ne_zero] using ht

omit [DecidableEq n] in
theorem pd_of_lift_right [Nonempty m] {Q : Op n}
    (h : (matKron (1 : Op m) Q).PosDef) : Q.PosDef := by
  have hq := posDef_matPtrace1 h
  rw [matPtrace1_matKron, trace_one] at hq
  have ht := posDef_smul_real hq (inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := m)) :
    (0 : ℝ) < Fintype.card m))
  simpa [smul_smul, Fintype.card_ne_zero] using ht

omit [DecidableEq m] in
theorem sandwich_mono {X Y : Op m} (h : X ≤ Y) (T : Op m) :
    Tᴴ * X * T ≤ Tᴴ * Y * T := by
  rw [Matrix.le_iff]
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same T

/-- The matrix step in the product-state argument of Section 3.1. -/
theorem factor_domination {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix (m × n) α ℂ) (B : Matrix α (m × n) ℂ)
    {X : Op (m × n)} {P : Op m} {Q : Op n}
    (hx : X.PosDef) (hp : P.PosDef) (hq : Q.PosDef)
    (hab : A * B = X) (ha : A * Aᴴ = matKron P (1 : Op n))
    (hb : Bᴴ * B = matKron (1 : Op m) Q) :
    X ≤ matKron (hermFn hp.1 sqrt) (hermFn hq.1 sqrt) := by
  let F := hermFn hp.1 sqrt
  let G := hermFn hq.1 sqrt
  have hf : F.PosDef := pd_root hp
  have hg : G.PosDef := pd_root hq
  let D := hermFn hf.1 (·⁻¹)
  have hd : D.PosDef := hermFn_posDef _ (fun i => inv_pos.mpr (hf.eigenvalues_pos i))
  have fd : F * D = 1 := hermFn_inv_mul hf
  have df : D * F = 1 := mul_hermFn_inv hf
  let U := matKron D (1 : Op n)
  let T := matKron F (1 : Op n)
  have hu : U.PosDef := matKron_posDef hd PosDef.one
  have ht : T.PosDef := matKron_posDef hf PosDef.one
  have ut : U * T = 1 := by rw [show U = matKron D 1 from rfl,
    show T = matKron F 1 from rfl, matKron_mul, df, one_mul, matKron_one]
  have tu : T * U = 1 := by unfold T U; rw [matKron_mul, fd, one_mul, matKron_one]
  have haa : (U * A) * (U * A)ᴴ = 1 := by
    have hT : A * Aᴴ = T * T := by
      unfold T F
      rw [ha, matKron_mul, hermFn_sqrt_sq hp.posSemidef, one_mul]
    rw [conjTranspose_mul, hu.1.eq, ← Matrix.mul_assoc, Matrix.mul_assoc U A, hT,
      ← Matrix.mul_assoc U T, ut, one_mul, tu]
  have hux : (U * X * U).PosDef := by
    simpa only [hu.1.eq] using hx.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu.isUnit)
  have he := contraction_square (U * A) (B * U) haa
  rw [← Matrix.mul_assoc (U*A) B U, Matrix.mul_assoc U A B, hab, hux.1.eq,
    conjTranspose_mul, hu.1.eq, ← Matrix.mul_assoc (U*Bᴴ) B U, Matrix.mul_assoc U Bᴴ B, hb] at he
  have heq : U * matKron (1 : Op m) Q * U = matKron D G * matKron D G := by
    unfold U G
    rw [matKron_mul, matKron_mul, matKron_mul, one_mul, mul_one, mul_one,
      hermFn_sqrt_sq hq.posSemidef]
  rw [heq] at he
  have hc := sandwich_mono (square_order hux (matKron_posDef hd hg) he) T
  rw [ht.1.eq, ← Matrix.mul_assoc T (U * X) U, ← Matrix.mul_assoc T U X, tu,
    one_mul, Matrix.mul_assoc X U T, ut, mul_one] at hc
  unfold T at hc
  rw [matKron_mul, matKron_mul, fd, one_mul, one_mul, mul_one] at hc
  exact hc

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def leftGram {α : Type} [Fintype α] (L : α → Op ι) := ∑ i, L i * (L i)ᴴ
def rightGram {α : Type} [Fintype α] (R : α → Op κ) := ∑ i, (R i)ᴴ * R i

theorem product_domination [Nonempty ι] [Nonempty κ] {α : Type} [Fintype α]
    {X : Op (ι × κ)} (hx : X.PosDef) (L : α → Op ι) (R : α → Op κ)
    (e : X = ∑ i, L i ⊗ₖ R i) :
    ∃ (hp : (leftGram L).PosDef) (hq : (rightGram R).PosDef),
      X ≤ matKron (hermFn hp.1 sqrt) (hermFn hq.1 sqrt) := by
  classical
  let A : Matrix (ι × κ) (α × (ι × κ)) ℂ :=
    Matrix.of fun a b => matKron (L b.1) (1 : Op κ) a b.2
  let B : Matrix (α × (ι × κ)) (ι × κ) ℂ :=
    Matrix.of fun a b => matKron (1 : Op ι) (R a.1) a.2 b
  have hab : A * B = X := by
    rw [e]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    change (matKron (L i) (1 : Op κ) * matKron (1 : Op ι) (R i)) a b = _
    rw [matKron_mul, mul_one, one_mul]
    rfl
  have ha : A * Aᴴ = matKron (leftGram L) (1 : Op κ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change _ = (∑ i, L i * (L i)ᴴ) a.1 b.1 * (1 : Op κ) a.2 b.2
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    change (matKron (L i) (1 : Op κ) * (matKron (L i) (1 : Op κ))ᴴ) a b = _
    rw [matKron_conjTranspose, conjTranspose_one, matKron_mul, one_mul]
    rfl
  have hb : Bᴴ * B = matKron (1 : Op ι) (rightGram R) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change _ = (1 : Op ι) a.1 b.1 * (∑ i, (R i)ᴴ * R i) a.2 b.2
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change ((matKron (1 : Op ι) (R i))ᴴ * matKron (1 : Op ι) (R i)) a b = _
    rw [matKron_conjTranspose, conjTranspose_one, matKron_mul, one_mul]
    rfl
  have hp : (leftGram L).PosDef := by
    apply pd_of_lift_left (n := κ)
    rw [← ha]
    apply PosDef.mul_conjTranspose_self
    intro x y hxy
    apply vecMul_injective_of_isUnit hx.isUnit
    change x ᵥ* A = y ᵥ* A at hxy
    change x ᵥ* X = y ᵥ* X
    rw [← hab, ← vecMul_vecMul, ← vecMul_vecMul, hxy]
  have hq : (rightGram R).PosDef := by
    apply pd_of_lift_right (m := ι)
    rw [← hb]
    apply PosDef.conjTranspose_mul_self
    intro x y hxy
    apply mulVec_injective_of_isUnit hx.isUnit
    rw [← hab, ← mulVec_mulVec, ← mulVec_mulVec, hxy]
  exact ⟨hp,hq,factor_domination A B hx hp hq hab ha hb⟩

end JointAreaLaws
