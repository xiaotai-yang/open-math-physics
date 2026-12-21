import JointAreaLaws.Distill.Local
import JointAreaLaws.Lower.Boltzmann

/-! Orthogonal decompositions with unnormalized vectors. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {X Y : Type} [Fintype X] [Fintype Y]

def br (x y : X → ℂ) := ∑ t,star (x t)*y t

theorem br_self (x : X → ℂ) : br x x = (mass x:ℂ) := by
  simp only [br, mass, Complex.ofReal_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

theorem br_star (x y : X → ℂ) : star (br x y) = br y x := by
  simp [br,star_sum,mul_comm]

theorem br_add (x y z : X → ℂ) : br x (y+z) = br x y + br x z := by
  simp only [br,Pi.add_apply,mul_add,sum_add_distrib]

theorem br_sub (x y z : X → ℂ) : br x (y-z) = br x y - br x z := by
  simp only [br,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem br_scale (x y : X → ℂ) (z : ℂ) : br x (z • y) = z * br x y := by
  simp only [br,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]

omit [Fintype Y] in
theorem br_sum (x : X → ℂ) (s : Finset Y) (f : Y → X → ℂ) :
    br x (∑ i ∈ s, f i) = ∑ i ∈ s, br x (f i) := by
  simp only [br,sum_apply,mul_sum]
  rw [sum_comm]

theorem mass_scale (x : X → ℂ) (z : ℂ) : mass (z • x) = ‖z‖^2 * mass x := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

theorem mass_orth {x y : X → ℂ} (h : br x y = 0) : mass (x+y) = mass x + mass y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← br_self,br_add,← br_star x,← br_star y,
    br_add,br_add,h,← br_star x y,h,star_zero,add_zero,zero_add,br_star,br_star,br_self,br_self]

theorem mass_proj (u v : X → ℂ) {d : ℝ} (hu : mass u = d) (hd : 0 < d) :
    mass (v - (br u v / (d:ℂ)) • u) + ‖br u v‖^2/d = mass v := by
  let z := br u v / (d:ℂ)
  have h : br u (v-z • u) = 0 := by
    rw [br_sub,br_scale,br_self,hu,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne'),sub_self]
  have he : br (v-z • u) (z • u) = 0 := by rw [br_scale,← br_star,h,star_zero,mul_zero]
  have hm := mass_orth he
  rw [sub_add_cancel,mass_scale,hu] at hm
  have hz : ‖z‖^2*d = ‖br u v‖^2/d := by
    rw [show z = _ from rfl, norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_pow]
    field_simp
  rw [hz] at hm
  exact hm.symm

variable {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]

/-- Unnormalized maximally entangled vector. -/
def epr (O : Type) [DecidableEq O] : Vec O O := fun z => if z.1=z.2 then 1 else 0

omit [Nonempty O] in
theorem epr_mass : mass (epr O) = Fintype.card O := by
  rw [mass,Fintype.sum_prod_type]
  simp [epr,apply_ite]

def rest (v : Vec O O) := v - (br (epr O) v / (Fintype.card O:ℂ)) • epr O

theorem rest_loss (v : Vec O O) : mass (rest v) +
    ‖∑ a, v (a,a)‖^2 / (Fintype.card O : ℝ) = mass v := by
  have h := mass_proj (epr O) v epr_mass (by positivity)
  simp only [Complex.ofReal_natCast] at h
  have hh : br (epr O) v = ∑ a,v (a,a) := by simp [br,Fintype.sum_prod_type,epr,ite_mul]
  unfold rest
  rwa [← hh]

theorem rest_add (v : Vec O O) (z : ℂ) : rest (v + z • epr O) = rest v := by
  have hn : (Fintype.card O:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rest,rest,br_add,br_scale,br_self,epr_mass,Complex.ofReal_natCast,
    add_div,mul_div_cancel_right₀ _ hn,add_smul]
  abel

end JointAreaLaws.Distill
