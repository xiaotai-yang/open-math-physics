import JointAreaLaws.Device.Comparison

/-! The normalized trial isometry on the decoded memory and the
unchanged leads. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Equiv Tree Clock Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

abbrev Input (R : Type) (m : ℕ) := Address R m → Bool
variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
  {m n : ℕ} {q : ℝ}

def pathScalar (q : ℝ) (j : Index R m n) :=
  if j.2 = zeroWork R m n then worldWeight q j.1 / √(Clock.volume R m n q) else 0

def assign (z : Raw R m n) := content (alphabet m) z.2.1
def coeff (q : ℝ) (z : Raw R m n) :=
  pathScalar q (z.1,z.2.2) * √(density (alphabet m) z.2.1)

def spread (q : ℝ) (n : ℕ) :
    Matrix (Raw R m n × Y) (Input R m × Y) ℂ :=
  Matrix.of fun u v => if (assign u.1,u.2) = v then (coeff q u.1 : ℂ) else 0

def trial (q : ℝ) (n : ℕ) (u : Input R m × Y → ℂ) :=
  spread q n *ᵥ u

theorem trial_entry (q : ℝ) (n : ℕ) (u : Input R m × Y → ℂ) (z : Raw R m n) (i) :
    trial q n u (z,i) = (coeff q z : ℂ)*u (assign z,i) := by
  simp [trial,spread,mulVec,dotProduct,ite_mul]

theorem pathScalar_sum (R : Type) [Fintype R] [DecidableEq R] (m n : ℕ) (q : ℝ) :
    ∑ j : Index R m n,pathScalar q j ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pathScalar,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_eq',mem_univ,if_true,
    div_pow,sq_sqrt (Clock.volume_pos R m n q).le,← sum_div]
  exact div_self (Clock.volume_pos R m n q).ne'

theorem weighted_sum (q : ℝ) (hn : 2^m ≤ n+1) (F : Input R m → ℂ) :
    ∑ z : Raw R m n, ((coeff q z ^2:ℝ):ℂ)*F (assign z) = ∑ x,F x := by
  rw [split]
  have he (j : Index R m n) :
      (∑ x, ((coeff q (merge j x)^2:ℝ):ℂ) * F (assign (merge j x))) =
        ((pathScalar q j^2:ℝ):ℂ)*∑ a,F a := by
    simp only [coeff,merge,assign,mul_pow,sq_sqrt (density_nn _ _),Complex.ofReal_mul,mul_assoc]
    rw [← mul_sum]
    congr 1
    rw [← sum_fiberwise univ (content (alphabet m))]
    refine sum_congr rfl fun a _ => ?_
    trans (↑(∑ x : Book R m n with content (alphabet m) x = a, density (alphabet m) x) : ℂ) * F a
    · rw [Complex.ofReal_sum,sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [density_sum _ hn,Complex.ofReal_one,one_mul]
  simp_rw [he]
  rw [← sum_mul,← Complex.ofReal_sum,pathScalar_sum,Complex.ofReal_one,one_mul]

theorem spread_iso (R Y : Type) [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    (q : ℝ) (hn : 2^m ≤ n+1) :
    (spread (R := R) (m := m) (Y := Y) q n)ᴴ * spread (R := R) (m := m) (Y := Y) q n = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  let F (a : Input R m) : ℂ := if a = x ∧ i = j ∧ x = y then 1 else 0
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  trans ∑ z : Raw R m n,((coeff q z ^2:ℝ):ℂ)*F (assign z)
  · refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single i]
    · simp only [spread,conjTranspose_apply,of_apply,Prod.mk.injEq,F,and_true,
        apply_ite (star : ℂ → ℂ),Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
      by_cases he : assign z = x <;> simp [he,sq,ite_and,mul_ite]
      split_ifs <;> rfl
    · intro k _ hk
      simp [spread,conjTranspose_apply,hk]
    simp
  rw [weighted_sum q hn]
  simp [F,ite_and,Matrix.one_apply,and_comm]

variable (u : Input R m × Y → ℂ) (n : ℕ)

theorem slice_trial (q : ℝ) (j : Index R m n) :
    slice (trial q n u) j =
      propagate (alphabet m) (fun a => pathScalar q j • (WithLp.toLp 2 (fun y => u (a,y)):Waves Y)) n := by
  funext x
  ext y
  change trial q n u (merge j x,y) = _
  rw [trial_entry]
  rw [propagate,coeff,Complex.ofReal_mul]
  change (pathScalar q j:ℂ) * _ * _ = (√(density (alphabet m) x):ℂ) * ((pathScalar q j:ℂ)*u (content (alphabet m) x,y))
  rw [mul_comm (pathScalar q j:ℂ),mul_assoc];rfl

theorem across_trial (q : ℝ) (y) :
    across (trial q n u) y =
    ((√(Clock.volume R m n q):ℂ)⁻¹) • initial q n (fun a => u (a,y)) := by
  funext z
  rw [across,trial_entry]
  simp only [assign,coeff,pathScalar,initial,propagate,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul]
  split
  · change _ = _ * (_ * ((√(density (alphabet m) z.2.1):ℂ) * u (content (alphabet m) z.2.1,y)))
    push_cast;ring
  · simp

theorem trial_clean (q : ℝ) : Exact (trial q n u) := by
  intro z hz
  by_contra ht
  have he : density (alphabet m) z.2.1 = 0 := if_neg ht
  apply hz
  ext i
  change trial q n u (z,i) = 0
  rw [trial_entry,coeff,he];simp

theorem trial_zero (hq : |q| ≤ 1) : energy hq (trial q n u) = 0 := by
  refine sum_eq_zero fun y _ => ?_
  rw [across_trial,← combo_eq]
  have he := cost_zero hq (fun a => u (a,y)) n
  rw [← combo_eq] at he
  change form (combo hq R m n) (((√(Clock.volume R m n q):ℂ)⁻¹) •
    (initial q n (fun a => u (a,y)) ∘ (encode R m n).symm)) = 0
  rw [Wire.form_scalar,he,mul_zero]

end JointAreaLaws.Device
