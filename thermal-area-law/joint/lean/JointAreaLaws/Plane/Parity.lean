import JointAreaLaws.Plane.Bit

/-! An endpoint correlation with a parity string detects conditional
mutual information. The middle system may have arbitrary dimension. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs CkgGap Finset Real Equiv
open scoped ComplexOrder MatrixOrder Kronecker

def bitSign (b : Bool) : ℂ := if b then -1 else 1
@[simp] theorem bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by cases b <;> simp [bitSign]
@[simp] theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by cases b <;> simp [bitSign]
@[simp] theorem bitSign_star (b : Bool) : star (bitSign b) = bitSign b := by cases b <;> simp [bitSign]

theorem star_sign {z : ℂ} (h : z*z = 1) : star z = z := by
  have he : (z-1)*(z+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with he|he
  · rw [sub_eq_zero.mp he,star_one]
  rw [eq_neg_of_add_eq_zero_left he];simp

variable {B : Type} [Fintype B] [DecidableEq B]
abbrev Ends (B : Type) := (Bool × B) × Bool

def string (b : B → ℂ) : Op (Ends B) :=
  diagonal (fun x => bitSign x.1.1 * b x.1.2 * bitSign x.2)

def diagonalFirst (ρ : State (Ends B)) :=
  ∀ x y : Ends B, x.1.1 ≠ y.1.1 → ρ.mat x y = 0

def reflected (ρ : State (Ends B)) (b : B → ℂ) :=
  ∀ a i c a' j c', ρ.mat ((!a,i),!c) ((!a',j),!c') =
      (b i * b j) * ρ.mat ((a,i),c) ((a',j),c')

omit [Fintype B] in
theorem string_star {b : B → ℂ} (h : ∀ x, b x * b x = 1) : (string b)ᴴ = string b := by
  ext x y
  by_cases e : x = y
  · subst y
    simp only [conjTranspose_apply,string,diagonal_apply_eq,StarMul.star_mul,bitSign_star,star_sign (h _)]
    ring
  rw [conjTranspose_apply,string,diagonal_apply_ne _ e,diagonal_apply_ne _ (Ne.symm e),star_zero]

theorem string_sq {b : B → ℂ} (h : ∀ x, b x * b x = 1) : string b * string b = 1 := by
  rw [string,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  rw [mul_mul_mul_comm,bitSign_sq,mul_one,mul_mul_mul_comm,bitSign_sq,h,one_mul]

theorem neutral_string (σ : State (Ends B)) {b : B → ℂ} (h : ∀ x, b x * b x = 1) :
    neutral σ.mat (string b) = 1 := by
  rw [neutral,wr_mean,wl_mean,string_star h,string_sq h,σ.mean_one,Complex.one_re];norm_num

theorem flipped_positive {ρ : State (Ends B)} (h : diagonalFirst ρ) :
    ((forgetBit ρ).mat - (ρ.mat-(forgetBit ρ).mat)).PosSemidef := by
  let f : Ends B → Ends B := fun x => ((!x.1.1,x.1.2),x.2)
  have he : (forgetBit ρ).mat - (ρ.mat-(forgetBit ρ).mat) = ρ.mat.submatrix f f := by
    ext ⟨⟨a,i⟩,c⟩ ⟨⟨a',j⟩,c'⟩
    rw [Matrix.sub_apply,Matrix.sub_apply,blank_entry,submatrix_apply]
    by_cases e : a = a'
    · subst a';cases a <;> simp [f] <;> ring
    rw [if_neg e,h _ _ e,h _ _ (by simp [f,e])];simp
  rw [he];exact ρ.psd.submatrix _

theorem reflected_blank {ρ : State (Ends B)} {b : B → ℂ} (hr : reflected ρ b)
    (a i a' j) :
    (forgetBit ρ).mat ((a,i),true) ((a',j),true) =
      (b i*b j) * (forgetBit ρ).mat ((a,i),false) ((a',j),false) := by
  rw [blank_entry,blank_entry]
  split
  · have he := hr false i false false j false
    have he' := hr true i false true j false
    simp only [Bool.not_false,Bool.not_true] at he he'
    rw [he,he'];ring
  simp

theorem hide_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {X : Op (I × J)}
    (h : matPtrace2 X = 0) (A : Op I) : dotR (keep J A) X = 0 := by
  rw [dotR,keep,conjTranspose_kronecker,conjTranspose_one,trace_mul_comm,
    show _ ⊗ₖ _ = matKron Aᴴ (1:Op J) from rfl,trace_mul_matKron_left,h,zero_mul,trace_zero,
    Complex.zero_re]

theorem hide_string {ρ : State (Ends B)} {b : B → ℂ}
    (h : ∀ x, b x * b x = 1) (hr : reflected ρ b) :
    hidden (forgetBit ρ).mat (string b) := by
  apply hide_trace
  let Q := (forgetBit ρ).mat
  ext ⟨a,i⟩ ⟨a',j⟩
  simp only [matPtrace2,Fintype.sum_bool,string,Matrix.add_apply,diagonal_mul,mul_diagonal,
    Matrix.zero_apply]
  rw [reflected_blank hr]
  have he : (bitSign a * b i + bitSign a' * b j) * (b i * b j) * Q ((a,i),false) ((a',j),false) =
      (bitSign a * b i + bitSign a' * b j) * Q ((a,i),false) ((a',j),false) := by
    by_cases e : a = a'
    · subst a'
      congr 1
      linear_combination (bitSign a * b j) * h i + (bitSign a * b i) * h j
    unfold Q
    rw [blank_entry,if_neg e,mul_zero,mul_zero]
  unfold Q at he
  simp only [bitSign,ite_true,Bool.false_eq_true,if_false] at he ⊢
  linear_combination -he

theorem hidden_mean {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {Q T : Op (I × J)} (h : hidden Q T) : (Q*T).trace.re = 0 := by
  have he := h 1
  rw [dotR,keep,one_kronecker_one,conjTranspose_one,one_mul,trace_add,trace_mul_comm T Q,
    Complex.add_re] at he
  linarith

theorem parity_lower {ρ : State (Ends B)} {b : B → ℂ} (hp : ρ.Faithful)
    (ha : diagonalFirst ρ) (h : ∀ x, b x * b x = 1) (hr : reflected ρ b)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hw : d ≤ (ρ.mean (string b)).re) :
    d^6/8388608 ≤ conditional ρ := by
  have ho := hide_string h hr
  rw [conditional_eq hp]
  refine loss_bound hp (blank_faithful hp) (flipped_positive ha) hd hd' (string b) ?_
    (neutral_string _ h).le ho
  rw [dotR_sub',pair_mean,pair_mean,string_star h,
    show ((forgetBit ρ).mean (string b)).re = 0 from hidden_mean ho,sub_zero]
  exact hw

end JointAreaLaws.Plane
