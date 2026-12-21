import JointAreaLaws.Channel.Accuracy
import JointAreaLaws.Search.Value

/-! Euler factors for the interior links of an elementary core step, with simultaneous contraction, network and first-order estimates. -/
noncomputable section
namespace JointAreaLaws.Step
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {A B X : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype X] [DecidableEq X] [Nonempty X] {k : ℕ} {W : Fin k → Type}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]

abbrev Terms (X : Type) := List (ℂ × Op X)

def mat (L : Terms X) : Op X := (L.map fun w => w.1 • w.2).sum
def mass (L : Terms X) := (L.map fun w => ‖w.1‖).sum

def interior (L : Terms X) (z : ℂ) : Op X :=
  (L.map fun w => 1 + (z*w.1) • w.2).prod

def Local (L : Terms (Space A B W)) :=
  ∀ w ∈ L,Net.Link w.2 ∧ ‖w.2‖ ≤ 1

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem mass_pos (L : Terms X) : 0 ≤ mass L := by
  induction L with
  | nil => simp [mass]
  | cons w L ih => exact add_nonneg (norm_nonneg _) ih

theorem interior_expansion {L : Terms X} (h : ∀ w ∈ L,‖w.2‖ ≤ 1) (z : ℂ) :
    Expansion (interior L z) (z • mat L) (‖z‖ * mass L) := by
  induction L with
  | nil => simpa [interior,mat,mass] using (Expansion.identity (A := Op X))
  | cons w L ih =>
    have hn : ‖(z*w.1) • w.2‖ ≤ ‖z‖ * ‖w.1‖ := by
      rw [norm_smul,norm_mul]
      exact mul_le_of_le_one_right (by positivity) (h _ (by simp))
    have ht := (Expansion.euler hn).mul (ih fun q hq => h _ (by simp [hq]))
    simpa only [mat,mass,interior,List.map_cons,List.sum_cons,List.prod_cons,mul_add,smul_add,
      smul_smul] using ht

variable {L : Terms (Space A B W)}

theorem Local.bound (h : Local L) (z : ℂ) :
    Net.Bound (interior L z) 0 (‖z‖*mass L) := by
  induction L with
  | nil =>
    have he := Net.bound_ends (W := W) (x := 0) (1:Op A) (1:Op B) (a := 0) (b := 0)
      (by simp [opNorm_one]) (by simp [opNorm_one])
    simpa [matKron_one,mass,interior] using he
  | cons w L ih =>
    have ha := ((h w (by simp)).1.bound (z*w.1)).mul
      (ih (fun q hq => h q (by simp [hq]))) le_rfl le_rfl (by norm_num)
    simpa only [mass,List.map_cons,List.sum_cons,mul_add,norm_mul,zero_add,interior,
      List.prod_cons] using ha

omit [Nonempty A] [Nonempty B] [∀ (i : Fin k), Nonempty (W i)] in
theorem Local.sum (h : Local L) : Net.LocalSum (mat L) (mass L) := by
  induction L with
  | nil => exact .zero
  | cons w L ih =>
    exact .add (.single (h w (by simp)).1 w.1) (ih fun q hq => h q (by simp [hq]))

theorem Local.expansion (h : Local L) (z : ℂ) :
    Expansion (interior L z) (z • mat L) (‖z‖*mass L) :=
  interior_expansion (fun w hw => (h w hw).2) z

theorem Local.norm (h : Local L) : ‖mat L‖ ≤ mass L := by simpa using (h.expansion 1).size

def pin (W : Fin k → Type) [∀ i,DecidableEq (W i)] (P : Op A) (Q : Op B) :
    Op (Space A B W) := word P Q (fun _ => 1)

omit [Nonempty A] [Nonempty B] in
theorem pin_norm {P : Op A} {Q : Op B} (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) :
    ‖pin W P Q‖ ≤ 1 := by
  rw [pin,word_id_middle]
  apply (op_kron_le _ _).trans
  exact mul_le_one₀ ((op_kron_le _ _).trans (mul_le_one₀ hp (opNorm_nonneg _) hq))
    (opNorm_nonneg _) opNorm_one.le

def controlled (L : Terms (Space A B W)) (z : ℂ) {C D : Type} (P : C → Op A) (Q : D → Op B) :=
  fun a b => pin W (P a) (Q b) * interior L z

theorem Local.controlled (h : Local L) (z : ℂ) {C D : Type} {P : C → Op A} {Q : D → Op B}
    (hp : ∀ a,‖P a‖ ≤ 1) (hq : ∀ b,‖Q b‖ ≤ 1) :
    Cost (Step.controlled L z P Q) (‖z‖*mass L) ∧
    ∀ a b,‖Step.controlled L z P Q a b‖ ≤ exp (‖z‖*mass L) := by
  constructor
  · have ht := (Cost.ends (W := W) hp hq).mul (Cost.const (h.bound z))
    rwa [zero_add] at ht
  intro a b
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pin_norm (hp a) (hq b))).trans (h.expansion z).value)


end JointAreaLaws.Step
