import JointAreaLaws.Input.Unit

/-! The exact coefficients used for local evolution and probe expansion. They are bounded before interpreting the enlarged local registers. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {d R p k : ℕ} {Λ : Box 1 d} {Z : Λ.Region} {M : Op Λ.Config}

def Table.energy (d p : ℕ) (b : ℚ) (T : Table) (u : Pairing d k) :=
  Gaussian.times (Gaussian.real b) (pad d T.1.length (symmetric (T.read d p)) u)
def Table.probe (d p : ℕ) (T : Table) (u : Pairing d k) :=
  pad d T.1.length (attenuate d k p (T.read d p)) u

theorem read_norm (p : ℕ) (h : ‖M‖ ≤ 1) {i j : ℕ} (hi : i < d^Z.card) (hj : j < d^Z.card) :
    ‖value ((record p Z M).read d p i j)‖ ≤ 1+2*tiny p := by
  rw [Table.read,lookup p Z M ⟨i,hi⟩ ⟨j,hj⟩,localEntry]
  have ht := (entry_le_norm M (Λ.configAt Z i) (Λ.configAt Z j)).trans h
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans (input_error _ _))).trans
    ((add_le_add le_rfl ht).trans_eq (add_comm ..))

theorem probe_norm (p : ℕ) (h : ‖M‖ ≤ 1) (u : Pairing d k) :
    ‖value ((record p Z M).probe d p u)‖ ≤ 1 := by
  have hl : 0 < 1+allowance d k p := by linarith [allowance_pos d k p]
  rw [Table.probe,pad,show (record p Z M).1.length = Z.card from sites_length _]
  split
  · rename_i hu
    rw [attenuate,Code.Gaussian.value_times,Code.Gaussian.value_real,norm_mul,shrink_norm,
      inv_mul_le_iff₀ hl,mul_one]
    apply (read_norm _ h hu.1 hu.2).trans
    exact add_le_add le_rfl (le_mul_of_one_le_left (by unfold tiny;positivity)
      (one_le_pow₀ (dim Λ)))
  simp

theorem energy_norm (p : ℕ) (h : ‖M‖ ≤ 1) (u : Pairing d k) {b : ℚ} (hb : 0 < (b:ℝ)) :
    ‖value ((record p Z M).energy d p b u)‖ ≤ 3*(b:ℝ) := by
  rw [Table.energy,Code.Gaussian.value_times,Code.Gaussian.value_real,norm_mul,
    ← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg hb.le,mul_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [pad,show (record p Z M).1.length = Z.card from sites_length _]
  split
  · rename_i hu
    rw [symmetric,Code.Gaussian.value_times,Code.Gaussian.value_real,norm_mul,Code.Gaussian.add,adj,
      Code.Gaussian.value_conj]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
    rw [norm_star]
    norm_num
    have hl : tiny p ≤ 1 := Numeric.penalty_le p
    linarith [read_norm p h hu.1 hu.2,read_norm p h hu.2 hu.1]
  simp

theorem observable_expansion (p : ℕ) (h : Z.card ≤ k) (M : Op Λ.Config) :
    fixedProbe k p Z M =
      ∑ u : Pairing d k,value ((record p Z M).probe d p u) • unit Z u := by
  rw [fixedProbe,expansion _ h]
  simp only [Table.probe,show (record p Z M).1.length = Z.card from sites_length _]

namespace Source
variable (S : Source d R)
def part (Z : S.Λ.Region) := (S.B:ℂ) • adjusted S.p Z (S.term Z)

theorem part_eq (Z : S.Λ.Region) (h : Z ∈ S.zs) :
    S.part Z = ∑ u : Pairing d (regionCap R),value ((S.table Z).energy d S.p S.B u) • unit Z u := by
  rw [part,adjusted,expansion _ (S.support_size h),Finset.smul_sum]
  simp only [table,Table.energy,Code.Gaussian.value_times,Code.Gaussian.value_real,smul_smul,
    show (record S.p Z (S.term Z)).1.length = Z.card from sites_length _]

theorem part_h (Z : S.Λ.Region) : (S.part Z).IsHermitian :=
  (adjusted_h _ _ _).smul (by simp [IsSelfAdjoint])

theorem energy_sum : S.energy.mat = ∑ Z ∈ S.zs.toFinset,S.part Z := by
  rw [mat,model,Finset.smul_sum];rfl

theorem coefficient (Z : S.Λ.Region) (u : Pairing d k) :
    ‖value ((S.table Z).energy d S.p S.B u)‖ ≤ 3*(S.B:ℝ) :=
  energy_norm _ (S.norm Z) u (beta_pos _ S.positive)
end Source


end JointAreaLaws.Input
