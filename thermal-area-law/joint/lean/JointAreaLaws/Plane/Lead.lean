import JointAreaLaws.Plane.Jordan

/-! The two exact symmetries of a lead and the finite-temperature
conditional information estimate. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Finset Real

variable {m : ℕ}

def reflect (x : Lead m) : Lead m := ((!x.1.1,x.1.2),!x.2)

theorem reflect_twice : Function.Involutive (reflect (m := m)) := fun x => by simp [reflect]

def symmetry (m : ℕ) : Op (Lead m) := mono reflect fun x => total x.1.2

def firstZ (m : ℕ) : Op (Lead m) := diagonal fun x => bitSign x.1.1

theorem z_anti (j : Fin (m+2)) :
    firstZ m * major m j = -(major m j * firstZ m) := by
  cases j using Fin.cases
  · rw [major_head,headOp,firstZ,← mono_diag]
    refine mono_anti ?_ ?_
    · intro x;rfl
    intro x; simp only [firstFlip,bitSign_not,mul_one,one_mul,neg_neg]
  rw [major_succ,jordan,firstZ,← mono_diag]
  refine mono_anti ?_ ?_
  · intro x;rfl
  intro x;simp only [hopFlip,bitSign_not,id_eq];ring

theorem symmetry_factor (i : Fin (m+1)) (x : Lead m) :
    total x.1.2 * mark i (reflect x) = mark i x * total (turn i x.1.2) := by
  by_cases h : i = Fin.last m
  · subst i; simp only [mark,reflect,ending,ite_true,turn_last,bitSign_not];ring
  rw [total_turn (show i.val < m by rw [Fin.ext_iff,Fin.val_last] at h;omega)]
  simp only [mark,reflect,ending,if_neg h,bitSign_not];ring

theorem symmetry_major (j : Fin (m+2)) : Commute (symmetry m) (major m j) := by
  change _ * _ = _ * _
  cases j using Fin.cases
  · rw [major_head,headOp,symmetry,mono_pair,mono_pair]
    simp only [mul_one,one_mul];rfl
  case succ i =>
    rw [major_succ,jordan,symmetry,mono_pair,mono_pair]
    congr 1
    funext x
    simp only [hopFlip]
    rw [mul_left_comm, symmetry_factor];ring

def model (m : ℕ) (a : ℕ → ℝ) : Energy (Lead m) := (cliff m).spectral a
def lead (m : ℕ) (t : ℝ) := model m (profile (m+1) t)

theorem model_eq (m : ℕ) (a : ℕ → ℝ) :
    (model m a).mat = (cliff m).energy a := Energy.ofHermitian_mat _ _

theorem model_comm (a : ℕ → ℝ) (M : Op (Lead m))
    (h : ∀ i j, Commute M (major m i * major m j)) :
    Commute M (model m a).gibbs.mat := by
  apply gibbs_comm
  rw [model_eq,Majorana.energy]
  exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    (h i j).smul_right _

theorem lead_diagonal (m : ℕ) (a : ℕ → ℝ) : diagonalFirst (model m a).gibbs := by
  have h : Commute (firstZ m) (model m a).gibbs.mat := by
    apply model_comm
    intro i j
    change _ * _ = _ * _
    rw [← Matrix.mul_assoc,z_anti,Matrix.neg_mul,Matrix.mul_assoc,z_anti,Matrix.mul_neg,
      ← Matrix.mul_assoc]
    exact neg_neg _
  intro x y he
  have hz := congrArg (fun A : Op (Lead m) => A x y) h.eq
  simp only [firstZ,diagonal_mul,mul_diagonal] at hz
  have hd : bitSign x.1.1 ≠ bitSign y.1.1 := by
    generalize x.1.1 = i, y.1.1 = j at *
    cases i <;> cases j <;> simp_all [bitSign] <;> norm_num
  exact of_not_not fun h' => hd (mul_right_cancel₀ h' (hz.trans (mul_comm _ _)))

theorem lead_reflected (m : ℕ) (a : ℕ → ℝ) : reflected (model m a).gibbs total := by
  have h := model_comm a (symmetry m) (fun i j =>
    (symmetry_major i).mul_right (symmetry_major j))
  intro b i c b' j c'
  let x : Lead m := ((b,i),c)
  let y : Lead m := ((b',j),c')
  let M := (model m a).gibbs.mat
  have he : (symmetry m * M) x (reflect y) = (M * symmetry m) x (reflect y) :=
    congrArg (fun A : Op (Lead m) => A x (reflect y)) h.eq
  rw [symmetry,mono_mul,mono_mul' reflect_twice,reflect_twice] at he
  change total i * M (reflect x) (reflect y) = M x y * total j at he
  change M (reflect x) (reflect y) = total i * total j * M x y
  rw [mul_comm (total i) (total j),mul_assoc,mul_left_comm]
  calc
    _ = (total i*total i)*M (reflect x) (reflect y) := by rw [total_sq,one_mul]
    _ = _ := by rw [mul_assoc,he];ring

theorem lead_signal (t : ℝ) (ht : 0 < t) {k : ℕ} (hm : m = 4*k) :
    signal (m+1) t ≤ ((lead m t).gibbs.mean (string total)).re := by
  have h := (cliff m).endpoint (congrArg Nat.succ hm) ht
  rw [end_product hm,State.mean_neg,Complex.neg_re,neg_neg] at h
  exact h

theorem lead_information (t : ℝ) (ht : 0 < t) {k : ℕ} (hm : m = 4*k) :
    signal (m+1) t ^ 6 / 8388608 ≤ conditional (lead m t).gibbs :=
  parity_lower (lead m t).faithful (lead_diagonal _ _) total_sq (lead_reflected _ _)
    (signal_pos _ _) (signal_le _ ht) (lead_signal _ ht hm)

end JointAreaLaws.Plane
