import JointAreaLaws.Sampling.Grid

/-! Lagrange basis coefficients at integer nodes, scaled back to a small real interval. -/
noncomputable section
namespace JointAreaLaws.Sampling
open Real Finset Filter
open scoped Topology
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Polynomial
variable {n i k : ℕ}

def pol (n i : ℕ) := Lagrange.basis (range (n+1)) (fun j => (j:ℂ)) i

theorem basis_prod (s : Finset ℕ) (h : ∀ j ∈ s,j ≤ n) (i j : ℕ) :
    ‖(∏ l ∈ s,Lagrange.basisDivisor (i:ℂ) l).coeff j‖ * n^j ≤
      ∏ l ∈ s,2*(n:ℝ)/Nat.dist i l := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => simp [coeff_one]
  | insert l s hl ih =>
    have hn : (l:ℝ) ≤ n := by exact_mod_cast h l (mem_insert_self _ _)
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
    let P := ∏ l ∈ s,Lagrange.basisDivisor (i:ℂ) l
    let B := ∏ l ∈ s,2*(n:ℝ)/Nat.dist i l
    have hb : 0 ≤ B := by unfold B;positivity
    rw [prod_insert hl,prod_insert hl,Lagrange.basisDivisor,mul_assoc,sub_mul,
      coeff_C_mul,coeff_sub,coeff_C_mul,norm_mul,norm_inv,grid_distance]
    have he : ‖(X*P).coeff j‖ * n^j ≤ (n:ℝ)*B := by
      cases j with
      | zero => simp;positivity
      | succ j =>
        rw [coeff_X_mul,pow_succ',mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hh j) (by positivity)
    have hk : ‖(l:ℂ) * P.coeff j‖ * n^j ≤ (n:ℝ)*B := by
      rw [norm_mul,Complex.norm_natCast,mul_assoc]
      exact mul_le_mul hn (hh j) (by positivity) (by positivity)
    change (Nat.dist i l:ℝ)⁻¹ * ‖(X*P).coeff j - (l:ℂ)*P.coeff j‖ * _ ≤ _ * B
    rw [mul_assoc]
    have ha := mul_le_mul_of_nonneg_right (norm_sub_le ((X*P).coeff j) ((l:ℂ)*P.coeff j))
      (by positivity : 0 ≤ (n:ℝ)^j)
    rw [add_mul] at ha
    exact (mul_le_mul_of_nonneg_left (ha.trans (add_le_add he hk)) (by positivity :
      0 ≤ (Nat.dist i l:ℝ)⁻¹)).trans_eq (by ring)

theorem basis_coeff (hi : i ≤ n) (j : ℕ) : ‖(pol n i).coeff j‖ * (n:ℝ)^j ≤ 32^n :=
  (basis_prod _ (fun _ hj => Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)) _ _).trans
    (product_bound hi)

def radius : ℝ := 65536
def loc (n i : ℕ) : ℂ := (i:ℂ)/(radius*n)
def factor (k n i : ℕ) (w : ℂ) := ∑ j ∈ range k,(pol n i).coeff j * (radius*n*w)^j

theorem radius_ge : 2 ≤ radius := by unfold radius;norm_num
theorem radius_pos : 0 < radius := by linarith [radius_ge]

theorem loc_size (hn : 0 < n) (hi : i ≤ n) : ‖loc n i‖ ≤ 1/radius := by
  have hp := radius_pos
  rw [loc,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,Complex.norm_natCast,
    Complex.norm_natCast,div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hp.le

theorem loc_re (n i : ℕ) : loc n i = (↑((i:ℝ)/(radius*n)):ℂ) := by unfold loc;push_cast;rfl

theorem factor_size (hi : i ≤ n) {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖factor k n i w‖ ≤ k*(32^n*radius^k) := by
  have hr := radius_pos
  apply (norm_sum_le _ _).trans
  have hb (j) (hj : j ∈ range k) :
      ‖(pol n i).coeff j * ((radius:ℂ)*n*w)^j‖ ≤ 32^n*radius^k := by
    rw [norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
      Complex.norm_natCast,mul_pow,mul_pow]
    apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hw (n := j))) (norm_nonneg _)).trans
    rw [mul_comm (radius^j),← mul_assoc]
    exact mul_le_mul (basis_coeff hi j) (pow_le_pow_right₀ (by linarith [radius_ge])
      (mem_range.mp hj).le) (by positivity) (by positivity)
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range])


end JointAreaLaws.Sampling
