import JointAreaLaws.Rates.Grid

/-! Uniform constants for a layout, the coordinate descent ball and the penalty for a removed group. The small denominators keep these costs separate from the interpolation budget. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Segment Stitch
namespace Plan
variable (a : Plan) {b : ℝ}

abbrev k := 8*(2*a.u)
abbrev Inner (A : Type) (_ : Fin a.k) := A
abbrev Register (A : Type) := Segment.Cell A (a.Inner A)
abbrev Physical (A : Type) := Segment.Triple A (a.Inner A)

def link (b : ℝ) := a.base*b/100000
def ball (b : ℝ) := a.base*(b+1)/100
def fields (b : ℝ) := a.base*(b+1)/10

theorem link_nn (hb : 0 ≤ b) : 0 ≤ a.link b := by unfold link;positivity
theorem ball_nn (hb : 0 ≤ b) : 0 ≤ a.ball b := by unfold ball;positivity
theorem fields_nn (hb : 0 ≤ b) : 0 ≤ a.fields b := by unfold fields;positivity
theorem ku : a.k = 8*(2*a.u) := rfl

structure Alphabet (A : Type) [Fintype A] (a : Plan) : Prop where
  size : Fintype.card A ≤ a.L
  cost : log (Fintype.card A) * 1000000 ≤ a.L

variable {a} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

omit [DecidableEq A] [Nonempty A] in
theorem register_card : Fintype.card (a.Register A) = Fintype.card A^(a.k+2) := by
  simp only [Register,Cell,Space,Layer,Inner,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    pow_add,sq]
  exact mul_comm _ _

omit [DecidableEq A] in
theorem Alphabet.register (h : Alphabet A a) :
    log (Fintype.card (a.Register A)) ≤ a.base/10000 := by
  rw [register_card,Nat.cast_pow,log_pow,k,base]
  push_cast
  have hp := log_nonneg (Kernel.dim_one A)
  have ht : 8*(2*(a.u:ℝ))+2 ≤ 17*a.u := by linarith [a.wideR]
  linarith [mul_le_mul_of_nonneg_right ht hp,mul_le_mul_of_nonneg_right h.cost (Nat.cast_nonneg a.u)]

omit [DecidableEq A] in
theorem physical_log :
    log (Fintype.card (a.Physical A)) = 3*log (Fintype.card (a.Register A)) := by
  have he (T : Type) [Fintype T] [Nonempty T] :
      log (Fintype.card (T × T × T)) = 3*log (Fintype.card T) := by
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity)
      (by positivity),log_mul (by positivity) (by positivity)]
    ring
  exact he (a.Register A)

omit [DecidableEq A] in
theorem Alphabet.fields (h : Alphabet A a) (hb : 0 ≤ b) :
    log (Fintype.card (a.Physical A)) + 3*(2*a.link b) + 3*(2*a.ball b+1) ≤ a.fields b := by
  rw [physical_log,link,ball,Plan.fields]
  linarith [h.register,a.base_min,mul_nonneg a.base_pos.le hb]

omit [DecidableEq A] in
theorem Alphabet.radius (h : Alphabet A a) (hb : 0 ≤ b) :
    Grouped.radius A (a.Inner A) (a.link b) ≤ a.ball b := by
  rw [Grouped.radius,Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  change 4*(2*a.link b + 3*(2*a.link b) +
    (log (Fintype.card (a.Register A))+log (Fintype.card (a.Register A)))) ≤ _
  rw [link,ball];linarith [h.register,a.base_min,mul_nonneg a.base_pos.le hb]

omit [DecidableEq A] in
theorem Alphabet.charge (h : Alphabet A a) (hb : b ≤ (a.u:ℝ)^2) :
    Grouped.charge A (a.Inner A) (a.link b) a.u ≤ a.base := by
  have hh : 12*a.link b / a.u / a.u ≤ 12*a.base/100000 := by
    rw [div_le_iff₀ a.upos,div_le_iff₀ a.upos,link]
    linarith [mul_le_mul_of_nonneg_left hb a.base_pos.le]
  change allowance (a.Register A) (a.link b) a.u + allowance (a.Register A) (a.link b) a.u + 1 ≤ _
  rw [allowance]
  linarith [h.register,a.base_min]

omit [DecidableEq A] [Nonempty A] in
theorem axes_size :
    (Fintype.card (Search.Axis (a.Register A) (a.Register A)):ℝ) =
    8*(Fintype.card (a.Register A):ℝ)^2 := by
  simp only [Search.Axis,Search.Dir,Cells.Phase,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  push_cast;ring

omit [DecidableEq A] in
theorem Alphabet.axes (h : Alphabet A a) :
    (Fintype.card (Search.Axis (a.Register A) (a.Register A)):ℝ) ≤ exp (a.base/1000) := by
  rw [axes_size]
  have hh := power_exp (log_dim h.register) (Nat.cast_nonneg _) 2 (y := a.base/5000)
    (by push_cast;linarith)
  exact mul_exp (bound_exp (by norm_num : (8:ℝ) ≤ 1+7)) hh (sq_nonneg _)
    (by linarith [a.base_min])
end Plan


end JointAreaLaws.Rates
