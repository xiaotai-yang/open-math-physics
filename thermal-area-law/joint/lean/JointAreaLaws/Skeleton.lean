import JointAreaLaws.Volume
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Finite sections of a scalar kernel. One more row and column compute the
residual of cross interpolation exactly. This gives an alternative route
from determinant decay to projective bounds without Schur triangularization.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Finset CkgGap

structure Pivot {α γ : Type} (f : α → γ → ℂ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  row : I → α
  col : I → γ

attribute [instance] Pivot.fin Pivot.dec

namespace Pivot
variable {α γ : Type} {f : α → γ → ℂ} (P : Pivot f)

def mat : Matrix P.I P.I ℂ := Matrix.of fun i j => f (P.row i) (P.col j)
def size := Fintype.card P.I
def mass := ‖P.mat.det‖
def weight (y : γ) : P.I → ℂ := P.mat⁻¹ *ᵥ (fun i => f (P.row i) y)
def approx (x : α) (y : γ) := ∑ i, f x (P.col i) * P.weight y i

def empty (f : α → γ → ℂ) : Pivot f where
  I := Empty
  row := Empty.elim
  col := Empty.elim

@[simp] theorem size_empty : (empty f).size = 0 := rfl
@[simp] theorem mass_empty : (empty f).mass = 1 := by
  letI : IsEmpty (empty f).I := inferInstanceAs (IsEmpty Empty)
  rw [mass, Matrix.det_isEmpty, norm_one]

def extend (x : α) (y : γ) : Pivot f where
  I := P.I ⊕ Unit
  row := Sum.elim P.row (fun _ => x)
  col := Sum.elim P.col (fun _ => y)

@[simp] theorem size_extend (x : α) (y : γ) : (P.extend x y).size = P.size + 1 := by
  change Fintype.card (P.I ⊕ Unit) = _
  rw [Fintype.card_sum,show Fintype.card Unit = 1 from rfl]; rfl

theorem unit (h : 0 < P.mass) : IsUnit P.mat :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp h))

theorem extend_mass (h : 0 < P.mass) (x : α) (y : γ) :
    (P.extend x y).mass = P.mass * ‖f x y - P.approx x y‖ := by
  let B : Matrix P.I Unit ℂ := Matrix.of fun i _ => f (P.row i) y
  let C : Matrix Unit P.I ℂ := Matrix.of fun _ j => f x (P.col j)
  let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ => f x y
  have he : (P.extend x y).mat = Matrix.fromBlocks P.mat B C D := by
    ext a b
    cases a <;> cases b <;> rfl
  letI := (P.unit h).invertible
  rw [mass,he]
  change ‖(Matrix.fromBlocks P.mat B C D).det‖ = _
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (D - C * P.mat⁻¹ * B),norm_mul,Matrix.mul_assoc]
  rfl

theorem rank_bound {β : Type} [Fintype β] (L : β → α → ℂ) (R : β → γ → ℂ)
    (e : ∀ x y, f x y = ∑ i, L i x * R i y) (h : 0 < P.mass) :
    P.size ≤ Fintype.card β := by
  let A : Matrix P.I β ℂ := Matrix.of fun i j => L j (P.row i)
  let B : Matrix β P.I ℂ := Matrix.of fun i j => R i (P.col j)
  have he : P.mat = A * B := by ext i j; exact e _ _
  rw [size, ← Matrix.rank_of_isUnit P.mat (P.unit h), he]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

def replace (j : P.I) (y : γ) : Pivot f where
  I := P.I
  row := P.row
  col := Function.update P.col j y

theorem replacement (j : P.I) (y : γ) (h : 0 < P.mass) :
    (P.replace j y).mass = P.mass * ‖P.weight y j‖ := by
  let c := fun i => f (P.row i) y
  have he : (P.replace j y).mat = P.mat.updateCol j c := by
    change (Matrix.of fun i k => f (P.row i) (Function.update P.col j y k)) = _
    ext i k
    simp only [Matrix.of_apply,Matrix.updateCol_apply,Function.update_apply]
    split <;> rfl
  have eq : P.mat *ᵥ P.weight y = c := by
    rw [weight,mulVec_mulVec,Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (P.unit h)),one_mulVec]
  have hc : P.mat.cramer c = P.mat.det • P.weight y := by
    rw [cramer_eq_adjugate_mulVec, ← eq, mulVec_mulVec, adjugate_mul,
      smul_mulVec,one_mulVec]
  rw [mass,he]
  change ‖P.mat.cramer c j‖ = _
  rw [hc,Pi.smul_apply,smul_eq_mul,norm_mul]
  rfl

theorem entry_bound {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x y, ‖f x y‖ ≤ a) :
    P.mass ≤ (√(P.size : ℝ) * a) ^ P.size := by
  cases isEmpty_or_nonempty P.I with
  | inl h =>
    rw [mass,det_isEmpty,norm_one,size,Fintype.card_eq_zero,pow_zero]
  | inr h =>
    have hk : 0 < (Fintype.card P.I : ℝ) := by positivity
    have hs : matHsNormSq P.mat ≤ (Fintype.card P.I : ℝ)^2 * a^2 := by
      rw [matHsNormSq_eq_sum]
      calc
        _ ≤ ∑ _i : P.I, ∑ _j : P.I, a^2 := by
          apply sum_le_sum; intro i _
          apply sum_le_sum; intro j _
          exact pow_le_pow_left₀ (norm_nonneg _) (hf _ _) 2
        _ = _ := by simp [sq, mul_assoc]
    rw [mass, ← volume_square, size]
    refine (volume_bound _).trans (pow_le_pow_left₀
      (div_nonneg (matHsNorm_nonneg _) (Real.sqrt_nonneg _)) ?_ _)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hk), mul_right_comm, Real.mul_self_sqrt hk.le]
    apply le_of_sq_le_sq _ (by positivity)
    rw [matHsNorm_sq,mul_pow]
    exact hs

/-- A large minor yields either a good interpolant or a larger minor. -/
theorem approximate (f : α → γ → ℂ) (n : ℕ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ Q : Pivot f, Q.size = n+1 → Q.mass ≤ δ^(n+1)) :
    ∃ P : Pivot f, P.size ≤ n ∧ ∀ x y, ‖f x y - P.approx x y‖ ≤ δ := by
  classical
  by_contra! bad
  have step : ∀ k ≤ n, ∃ P : Pivot f, P.size = k ∧ δ^k ≤ P.mass := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨empty f,rfl,by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Q,hq,he⟩ := ih (by omega)
      obtain ⟨x,y,hxy⟩ := bad Q (by omega)
      refine ⟨Q.extend x y,by rw [size_extend,hq],?_⟩
      rw [extend_mass _ (lt_of_lt_of_le (by positivity) he),pow_succ]
      exact mul_le_mul he hxy.le hd.le (by unfold mass; positivity)
  obtain ⟨Q,hq,he⟩ := step n le_rfl
  obtain ⟨x,y,hxy⟩ := bad Q hq.le
  have hi := h (Q.extend x y) (by rw [size_extend,hq])
  have hpos : 0 < Q.mass := lt_of_lt_of_le (by positivity) he
  rw [extend_mass _ hpos,pow_succ] at hi
  exact (not_lt_of_ge hi) ((mul_le_mul_of_nonneg_right he hd.le).trans_lt
    (mul_lt_mul_of_pos_left hxy hpos))

/-- For finite-rank kernels one can interpolate exactly with coefficients
bounded by two. We only need a near maximizer of the determinant. -/
theorem stable (f : α → γ → ℂ) (r : ℕ)
    (hr : ∀ P : Pivot f, 0 < P.mass → P.size ≤ r)
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x y, ‖f x y‖ ≤ a) :
    ∃ P : Pivot f, P.size ≤ r ∧ (∀ x y, f x y = P.approx x y) ∧
      ∀ y i, ‖P.weight y i‖ ≤ 2 := by
  classical
  let ok (k : ℕ) := ∃ P : Pivot f, P.size = k ∧ 0 < P.mass
  let n := Nat.findGreatest ok r
  obtain ⟨Q,hq,hpos⟩ := show ok n from Nat.findGreatest_spec (Nat.zero_le r)
    (show ok 0 from ⟨empty f,rfl,by simp⟩)
  let S := {v : ℝ | ∃ P : Pivot f, P.size = n ∧ v = P.mass}
  have hb : BddAbove S := by
    refine ⟨(√(n:ℝ)*a)^n,?_⟩
    rintro x ⟨P,hn,rfl⟩
    rw [← hn]
    exact P.entry_bound ha hf
  have hm : Q.mass ∈ S := ⟨Q,hq,rfl⟩
  have hs := hpos.trans_le (le_csSup hb hm)
  obtain ⟨x,hx,hgt⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem hm)
    (show sSup S / 2 < sSup S by linarith)
  obtain ⟨P,hp,rfl⟩ := hx
  have pp : 0 < P.mass := by linarith
  refine ⟨P,hr P pp,?_,?_⟩
  · intro x y
    by_contra hne
    have he : 0 < (P.extend x y).mass := by
      rw [extend_mass _ pp]
      exact mul_pos pp (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hn : (P.extend x y).size ≤ n := Nat.le_findGreatest (hr _ he)
      (show ok _ from ⟨_,rfl,he⟩)
    rw [size_extend,hp] at hn
    omega
  · intro y i
    have hle := le_csSup hb (show (P.replace i y).mass ∈ S from ⟨P.replace i y,hp,rfl⟩)
    rw [replacement _ _ _ pp] at hle
    apply le_of_mul_le_mul_left _ pp
    linarith

end Pivot
end JointAreaLaws
