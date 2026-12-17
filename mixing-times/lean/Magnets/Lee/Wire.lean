import Magnets.Lee.Plane
import Magnets.Lee.Disk

/-! # Approximate identity joining one incoming and one outgoing bit -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

def UnitSign (s : ℝ) := s*s = 1
lemma UnitSign.flip (h : UnitSign s) : UnitSign (-s) := by rwa [UnitSign,neg_mul_neg]
lemma UnitSign.cases (h : UnitSign s) : s = 1 ∨ s = -1 := by
  have g : (s-1)*(s+1) = 0 := by unfold UnitSign at h;nlinarith
  exact (mul_eq_zero.mp g).imp sub_eq_zero.mp (fun q => by linarith)

def ray (s : ℝ) := pair 1 (s*Complex.I)
def chart (s : ℝ) (z : ℂ) := ray s + z • ray (-s)

lemma chart_open (p : UnitSign s) (v : ‖z‖ < 1) : pos s (chart s z) := by
  have a : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm,Complex.normSq_apply] at a
  rcases p.cases with rfl | rfl <;>
    simp [pos,area_eq,chart,ray,Complex.mul_re,Complex.mul_im] <;> nlinarith

def cap (s : ℝ) := vecMulVec (ray (-s)) (ray s)

lemma cap_join (p : UnitSign s) : cap s + cap (-s) = (2:ℂ) • (1:Op Bool) := by
  rcases p.cases with rfl|rfl <;> ext i j : 1 <;> cases i <;> cases j <;>
    norm_num [cap,ray,vecMulVec_apply,one_apply,Complex.I_mul_I]

def wire (s r : ℝ) := (1/2:ℂ) • (cap s + (r:ℂ) • cap (-s))

lemma wire_limit (p : UnitSign s) : wire s 1 = 1 := by
  rw [wire,Complex.ofReal_one,one_smul,cap_join p,smul_smul];norm_num

lemma wire_cont (s : ℝ) : Continuous (wire s) := by unfold wire;fun_prop

lemma cap_compare (p : UnitSign s) (L : Op Bool →ₗ[ℂ] ℂ)
    (h : ∀ Z, Pure s Z → L Z ≠ 0) : ‖L (cap (-s))‖ ≤ ‖L (cap s)‖ := by
  have g (z w : ℂ) (a : ‖z‖ < 1) (b : ‖w‖ < 1) :=
    h _ ⟨_,_,chart_open p.flip a,chart_open p b,rfl⟩
  refine disk_corner (C:=L (vecMulVec (ray s) (ray s)))
    (B:=L (vecMulVec (ray (-s)) (ray (-s)))) (fun z w a b => ?_)
  simpa only [chart,cap,neg_neg,add_vecMulVec,smul_vecMulVec,vecMulVec_add,vecMulVec_smul,
    map_add,map_smul,smul_eq_mul] using g w z b a

theorem wire_nonzero (p : UnitSign s) (L : Op Bool →ₗ[ℂ] ℂ)
    (h : ∀ Z, Pure s Z → L Z ≠ 0) (q : r ∈ Set.Ico (0:ℝ) 1) : L (wire s r) ≠ 0 := by
  have j := cap_compare p L h
  have g : L (cap s) ≠ 0 := by
    have b := chart_open p.flip (by simp : ‖(0:ℂ)‖ < 1)
    have c := chart_open p (by simp : ‖(0:ℂ)‖ < 1)
    simp only [chart,zero_smul,add_zero] at b c
    exact h _ ⟨_,_,b,c,rfl⟩
  rw [wire,map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul]
  refine mul_ne_zero (by norm_num) ?_
  intro e
  have k := congrArg Norm.norm (eq_neg_of_add_eq_zero_right e)
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.1] at k
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr g) q.2).not_ge
    (k.symm.le.trans (mul_le_mul_of_nonneg_left j q.1))

end Magnets.Lee
