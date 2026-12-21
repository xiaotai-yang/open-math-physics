import JointAreaLaws.Plane.Strings
import JointAreaLaws.Plane.Clifford
import JointAreaLaws.Plane.Monomial

/-! An explicit Clifford representation on the two boundary spins and
the m middle spins. Every neighboring product is a two-site operator. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Finset

variable {m : ℕ}

def firstFlip (x : Lead m) : Lead m := ((!x.1.1,x.1.2),x.2)

def hopFlip (j : Fin (m+1)) (x : Lead m) : Lead m := ((!x.1.1,turn j x.1.2),x.2)

def mark (j : Fin (m+1)) (x : Lead m) := bitSign x.1.1 * parity j x.1.2 * ending j x.2

theorem mark_sq (j : Fin (m+1)) (x : Lead m) : mark j x * mark j x = 1 := by
  unfold mark
  rw [mul_mul_mul_comm,ending_sq,mul_one,mul_mul_mul_comm,bitSign_sq,parity_sq,one_mul]

theorem mark_turn (i j : Fin (m+1)) (x : Lead m) :
    mark j (hopFlip i x) = if i < j then mark j x else -mark j x := by
  simp only [mark,hopFlip,bitSign_not,parity_turn]
  split <;> ring

theorem hop_twice (i : Fin (m+1)) : Function.Involutive (hopFlip i) := by
  intro x;simp [hopFlip,turn_turn]

def jordan (j : Fin (m+1)) := mono (hopFlip j) (fun x => -Complex.I * mark j x)

theorem jordan_star (j : Fin (m+1)) : (jordan j)ᴴ = jordan j := by
  apply mono_star (hop_twice j)
  intro x
  rw [mark_turn,if_neg (lt_irrefl _),StarMul.star_mul,star_sign (mark_sq j x)]
  simp;ring

theorem jordan_sq (j : Fin (m+1)) : jordan j * jordan j = 1 := by
  apply mono_sq (hop_twice j)
  intro x
  rw [mark_turn,if_neg (lt_irrefl _),mul_mul_mul_comm,neg_mul_neg,Complex.I_mul_I,
    mul_neg,mark_sq,neg_mul_neg,mul_one]

theorem jordan_anti {i j : Fin (m+1)} (h : i ≠ j) : jordan i * jordan j = -(jordan j * jordan i) := by
  apply mono_anti
  · intro x;simp only [hopFlip,turn_comm j i]
  intro x
  rw [mark_turn,mark_turn]
  rcases lt_or_gt_of_ne h with he|he
  · rw [if_pos he,if_neg he.not_gt];ring
  rw [if_neg he.not_gt,if_pos he];ring

def headOp (m : ℕ) := mono (firstFlip (m := m)) (fun _ => 1)

theorem head_anti (j : Fin (m+1)) : headOp m * jordan j = -(jordan j * headOp m) := by
  apply mono_anti
  · intro x;rfl
  intro x
  simp only [mark,firstFlip,bitSign_not];ring

def major (m : ℕ) (i : Fin (m+2)) : Op (Lead m) := Fin.cases (headOp m) (fun j => jordan j) i

@[simp] theorem major_head : major m 0 = headOp m := rfl
@[simp] theorem major_succ (i : Fin (m+1)) : major m i.succ = jordan i := rfl

def cliff (m : ℕ) : Majorana (m+1) (Lead m) where
  op := major m
  adj i := by
    cases i using Fin.cases
    · exact mono_star (a := fun _ : Lead m => (1:ℂ)) (fun x => show firstFlip (firstFlip x) = x from by simp [firstFlip])
        (fun _ => star_one _ |>.symm)
    exact jordan_star _
  sq i := by
    cases i using Fin.cases
    · exact mono_sq (a := fun _ : Lead m => (1:ℂ)) (fun x => show firstFlip (firstFlip x) = x from by simp [firstFlip])
        (fun _ => one_mul _)
    exact jordan_sq _
  anti := by
    intro i j hi
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · exact head_anti _
    · rw [major_head,major_succ,head_anti]
      exact (neg_neg _).symm
    · exact jordan_anti (fun h => hi (congrArg Fin.succ h))

theorem tail_product : jordan (Fin.last m) * headOp m = -Complex.I • string (total (m := m)) := by
  rw [jordan,headOp,mono_pair]
  have he : firstFlip ∘ hopFlip (Fin.last m) = id := by
    funext x; simp [Function.comp,firstFlip,hopFlip]
  rw [he,mono_diag,string]
  ext x y
  simp only [diagonal_apply,Matrix.smul_apply,smul_eq_mul,mark,ending,mul_one,total]
  split <;> simp

theorem end_product {k : ℕ} (hm : m = 4*k) :
    (cliff m).wave (Fin.last (m+1)) * (cliff m).wave 0 = -string total := by
  have h : (-Complex.I)^(m+1) = -Complex.I := by
    rw [hm,pow_succ,pow_mul,show (-Complex.I)^4 = 1 by rw [show 4 = 2*2 by decide,pow_mul,neg_sq,Complex.I_sq];norm_num,
      one_pow,one_mul]
  change ((-Complex.I)^(m+1) • jordan (Fin.last m)) *
    ((-Complex.I)^0 • headOp m) = _
  rw [h,pow_zero,one_smul,Matrix.smul_mul,tail_product,smul_smul,neg_mul_neg,Complex.I_mul_I,
    neg_one_smul]

end JointAreaLaws.Plane
