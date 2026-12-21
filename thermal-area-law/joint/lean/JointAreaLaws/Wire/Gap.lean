import JointAreaLaws.Wire.Frame
import JointAreaLaws.Lower.Eigenvectors

/-! Explicit product spectrum and ground-space estimate. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Gibbs Real Lower Finset
open scoped Matrix.Norms.L2Operator

structure Gapped (X : Type) [Fintype X] [DecidableEq X] (g : ℝ) where
  H : Energy X
  root : X
  zero : H.E root = 0
  gap : ∀ x, x ≠ root → 1 ≤ g*H.E x
  pos : 0 < g

namespace Gapped
variable {X : Type} [Fintype X] [DecidableEq X] {g : ℝ} (D : Gapped X g)

abbrev Ω : X → ℂ := fun i => D.H.U i D.root

theorem normal : star D.Ω ⬝ᵥ D.Ω = 1 := by
  change (D.H.Uᴴ * D.H.U) D.root D.root = _
  rw [D.H.star_mul_U,one_apply_eq]

theorem mass_ground : mass D.Ω = 1 := by
  have h := D.normal
  rw [mass_c] at h
  exact_mod_cast h

theorem ground : D.H.mat *ᵥ D.Ω = 0 := by
  letI : Nonempty X := ⟨D.root⟩
  change D.H.mat *ᵥ column D.H.gibbs D.root = _
  have he := eigen_column D.H D.root
  rwa [D.zero,Complex.ofReal_zero,zero_smul] at he

theorem energy_nn (v : X → ℂ) : 0 ≤ form D.H.mat v := by
  rw [spectral_form]
  apply sum_nonneg
  intro i _
  apply mul_nonneg _ (sq_nonneg _)
  by_cases h : i = D.root
  · rw [h,D.zero]
  exact nonneg_of_mul_nonneg_right (zero_le_one.trans (D.gap i h)) D.pos

theorem perp (v : X → ℂ) (h : star D.Ω ⬝ᵥ v = 0) : mass v ≤ g * form D.H.mat v := by
  have he : (D.H.Uᴴ *ᵥ v) D.root = 0 := h
  rw [spectral_form,← spec_mass D.H v,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = D.root
  · rw [hi,he];simp
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (D.gap i hi)

end Gapped

variable {I : Type} [Fintype I] [DecidableEq I]
open Pair

def cost (s : I → ℝ) (b : Words I) := ∑ i,if b i then 2*s i else 0

def heat (F : Pair I (Words I)) (s : I → ℝ) : Energy (Words I) :=
  ⟨F.frame,F.frame_unit,cost s⟩

theorem heat_mat (F : Pair I (Words I)) (s : I → ℝ) :
    (heat F s).mat = ((↑(∑ i,s i)):ℂ) • (1:Op (Words I)) + ∑ i,(s i : ℂ) • F.spin i := by
  let E := heat F s
  let M := ((↑(∑ i,s i)):ℂ) • (1:Op (Words I)) + ∑ i,(s i : ℂ) • F.spin i
  have he : M*E.U = E.U*diagonal (fun b => (E.E b:ℂ)) := by
    ext x b
    rw [mul_diagonal,mul_comm]
    change (M *ᵥ F.vector b) x = (cost s b:ℂ) * F.vector b x
    unfold M
    rw [add_mulVec,smul_mulVec,one_mulVec,sum_mulVec]
    simp only [smul_mulVec,F.vector_spec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,cost,Complex.ofReal_sum,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases b i <;> simp [sign]
    ring
  change E.U * diagonal _ * E.Uᴴ = M
  rw [← he,Matrix.mul_assoc,E.U_mul_star,mul_one]

omit [Fintype I] [DecidableEq I] in
theorem cost_nn {s : I → ℝ} {L : ℝ} (_hl : 0 < L) (h : ∀ i, 1 ≤ (2*L)*s i) (b : Words I) (i : I) :
    0 ≤ L * (if b i then 2*s i else 0) := by
  split
  · linarith [h i]
  simp

omit [DecidableEq I] in
theorem unit_gap {s : I → ℝ} {L : ℝ} (_hl : 0 < L) (h : ∀ i, 1 ≤ (2*L)*s i)
    (b : Words I) (hb : b ≠ fun _ => false) : 1 ≤ L * cost s b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  have ht : b i = true := Bool.eq_true_of_not_eq_false hi
  rw [cost,mul_sum]
  apply le_trans _ (single_le_sum (fun j _ => cost_nn _hl h b j) (mem_univ i))
  rw [if_pos ht];linarith [h i]

theorem heat_Z (F : Pair I (Words I)) (s : I → ℝ) :
    (heat F s).Z = ∏ i, (1+exp (-(2*s i))) := by
  have h (i : I) : 1+exp (-(2*s i)) = ∑ b : Bool, exp (-(if b then 2*s i else 0)) := by
    rw [Fintype.sum_bool];simp [add_comm]
  simp only [h,Fintype.prod_sum,heat,Energy.Z,cost,← sum_neg_distrib,exp_sum]

variable {n : ℕ}
abbrev PathBits (n : ℕ) := Words (Fin (n+1))
abbrev Registers (n : ℕ) := Pair (Fin (n+1)) (PathBits n)

def energy (G : Registers n) : Gapped (PathBits n) ((n:ℝ)+1) where
  H := heat (G.rotate (linkFrame n).u (linkFrame n).v) (linkFrame n).σ
  root := fun _ => false
  zero := by simp [heat,cost]
  pos := by positivity
  gap b hb := unit_gap (by positivity) (linkFrame n).lower b hb

theorem energy_eq (G : Registers n) :
    (energy G).H.mat = ((↑(∑ i,(linkFrame n).σ i)):ℂ) • (1:Op (PathBits n)) + G.bilinear (link n) := by
  rw [energy,heat_mat,G.rotate_sum (linkFrame n)]

theorem energy_Z (G : Registers n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ R : Energy (PathBits n), R.mat = (t:ℂ) • (energy G).H.mat ∧
      log R.Z ≤ (n+1:ℝ)*exp (-(t/(n+1:ℝ))) := by
  let D := energy G
  let F := G.rotate (linkFrame n).u (linkFrame n).v
  let s := (linkFrame n).σ
  let R := heat F (fun i => t*s i)
  refine ⟨R,?_,?_⟩
  · change _ = (t:ℂ) • (heat F s).mat
    unfold R
    rw [heat_mat,heat_mat,smul_add,Finset.smul_sum,smul_smul,← mul_sum]
    simp only [Complex.ofReal_mul,smul_smul]
  unfold R
  rw [heat_Z,log_prod (fun _ _ => by positivity)]
  calc
    _ ≤ ∑ _ : Fin (n+1), exp (-(t/(n+1:ℝ))) := by
      refine sum_le_sum fun i _ => ?_
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left,exp_le_exp,neg_le_neg_iff,div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left ((linkFrame n).lower i) ht
      unfold s;linarith
    _ = _ := by simp

end JointAreaLaws.Wire
