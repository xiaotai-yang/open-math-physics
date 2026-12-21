import JointAreaLaws.Wire.Simulator
import JointAreaLaws.Plane.Jordan

/-! Explicit Jordan–Wigner representation with two Majoranas per qubit.
The global parity anticommutes with all generators. -/
noncomputable section
namespace JointAreaLaws.Wire.Spins
open Matrix Gibbs Finset Plane
variable {n : ℕ}

def toggle (i : Fin n) := turn i.castSucc
def shade (i : Fin n) (x : Mid n) := parity i.castSucc x
def phase (t : Bool) (i : Fin n) (x : Mid n) : ℂ :=
  if t then -Complex.I * bitSign (x i) * shade i x else shade i x

def gamma (t : Bool) (i : Fin n) := mono (toggle i) (phase t i)

theorem shade_sq (i : Fin n) (x : Mid n) : shade i x * shade i x = 1 := parity_sq _ _

theorem shade_turn (i j : Fin n) (x : Mid n) :
    shade j (toggle i x) = if i < j then -shade j x else shade j x := by
  simp only [shade,toggle,parity_turn,Fin.castSucc_lt_castSucc_iff]

theorem toggle_self (i : Fin n) (x : Mid n) : toggle i x i = !x i := if_pos rfl

theorem toggle_away {i j : Fin n} (h : i ≠ j) (x : Mid n) : toggle i x j = x j :=
  if_neg (fun he => h (Fin.ext he.symm))

theorem phase_flip (t : Bool) (i : Fin n) (x : Mid n) :
    phase t i (toggle i x) = star (phase t i x) := by
  rw [phase,toggle_self,bitSign_not,shade_turn,if_neg (lt_irrefl _),phase]
  cases t
  · exact (star_sign (shade_sq _ _)).symm
  simp only [if_true,StarMul.star_mul,star_sign (shade_sq _ _),bitSign_star,star_neg,
    Complex.star_def,Complex.conj_I]
  ring

theorem phase_away (t : Bool) {i j : Fin n} (h : i ≠ j) (x : Mid n) :
    phase t j (toggle i x) = if i < j then -phase t j x else phase t j x := by
  rw [phase,phase,toggle_away h,shade_turn]
  split_ifs <;> ring

theorem phase_square (t : Bool) (i : Fin n) (x : Mid n) :
    phase t i x * phase t i (toggle i x) = 1 := by
  cases t
  · simp only [phase,Bool.false_eq_true,if_false,shade_turn,lt_self_iff_false,shade_sq]
  simp only [phase,if_true,shade_turn,lt_self_iff_false,if_false,toggle_self,bitSign_not]
  rw [mul_mul_mul_comm,shade_sq,mul_one,mul_mul_mul_comm,neg_mul_neg,Complex.I_mul_I,mul_neg (bitSign _),bitSign_sq,neg_mul_neg,one_mul]

theorem gamma_anti (s t : Bool) {i j : Fin n} (h : i ≠ j) :
    Anti (gamma s i) (gamma t j) := by
  refine mono_anti (fun _ => turn_comm _ _ _) ?_
  intro x
  rw [phase_away _ h,phase_away _ (Ne.symm h)]
  rcases lt_or_gt_of_ne h with e|e
  · rw [if_pos e,if_neg e.not_gt];ring
  rw [if_pos e,if_neg e.not_gt];ring

def system (n : ℕ) (s : Bool) : Family (Fin n) (Mid n) where
  op := gamma s
  star _ := mono_star (fun _ => turn_turn _ _) (phase_flip _ _)
  square _ := mono_sq (fun _ => turn_turn _ _) (phase_square _ _)
  anti h := gamma_anti _ _ h

theorem cross (i j : Fin n) : Anti (gamma false i) (gamma true j) := by
  by_cases he : i = j
  · subst j
    refine mono_anti (fun _ => rfl) ?_
    intro x
    simp only [phase,toggle_self,bitSign_not,if_true,shade_turn,lt_self_iff_false,if_false,
      Bool.false_eq_true];ring
  exact gamma_anti _ _ he

def Z (n : ℕ) := diagonal (total (m := n))

theorem Z_square (n : ℕ) : Z n * Z n = 1 := by
  rw [Z,diagonal_mul_diagonal,← diagonal_one]
  exact congrArg diagonal (funext total_sq)

theorem Z_star (n : ℕ) : (Z n)ᴴ = Z n := by
  ext x y
  by_cases h : x = y
  · subst y;rw [Z,conjTranspose_apply,diagonal_apply_eq,star_sign (total_sq _)]
  rw [Z,conjTranspose_apply,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h),star_zero]

theorem Z_anti (s : Bool) (i : Fin n) : Anti (Z n) (gamma s i) := by
  rw [Z,← mono_diag]
  refine mono_anti (fun _ => rfl) ?_
  intro x
  rw [toggle,total_turn (show i.castSucc.val < n from i.isLt),id_eq,mul_neg,neg_neg,mul_comm]

def chain (n : ℕ) : Line n where
  L := system (n+1) false
  R := system (n+1) true
  cross := cross
  P := Z _
  adj := Z_star _
  invol := Z_square _
  oddL := Z_anti _
  oddR := Z_anti _

end JointAreaLaws.Wire.Spins
