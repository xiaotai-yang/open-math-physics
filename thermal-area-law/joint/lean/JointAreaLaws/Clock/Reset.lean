import JointAreaLaws.Clock.Idle

/-! The reset operator and its norm on subsets with specified clocks
at rest. Its nonidle output has small total mass. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Real Finset Equiv Lower Tree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

def leakage (m : ℕ) (q : ℝ) := (Fintype.card (Stage m):ℝ)*q^2

def masked (v : Raw R m n → ℂ) (S : Finset (Joint R m n)) :=
  ∑ z : Raw R m n with restOn z.1 S,‖v z‖^2

theorem masked_nn (v : Raw R m n → ℂ) (S) : 0 ≤ masked v S := sum_nonneg fun _ _ => sq_nonneg _

theorem masked_empty (v : Raw R m n → ℂ) : masked v ∅ = Lower.mass v := by
  simp [masked,restOn,Lower.mass]

theorem reset_nonidle (e : Joint R m n) (q) (v : Raw R m n → ℂ)
    (P : Raw R m n → Prop) [DecidablePred P] :
    (∑ z with P z ∧ z.1 e ≠ idle m, ‖reset q e v z‖^2) =
    ∑ s : Stage m, ∑ z ∈ bases e,
      if P (splice e (showStage s) z) then q^2 * ‖v z‖^2 else 0 := by
  calc
    _ = ∑ z with awake e z, if P z then ‖reset q e v z‖^2 else 0 := by
      rw [sum_filter,sum_filter]
      apply sum_congr rfl;intro z _
      by_cases hp : P z <;> by_cases hi : z.1 e = idle m <;> by_cases hg : good z.1 e <;>
        simp [reset,awake,hp,hi,hg]
    _ = _ := by
      rw [awake_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun z hz => ?_
      rw [reset_splice _ _ _ _ hz,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem mask_splice (S : Finset (Joint R m n)) (e : Joint R m n)
    (z : Raw R m n) (hz : z ∈ bases e) (s : Stage m) :
    restOn (splice e (showStage s) z).1 S → restOn z.1 (insert e S) := by
  intro h
  rw [restOn,forall_mem_insert]
  refine ⟨(mem_bases.mp hz).1,fun i hi => ?_⟩
  by_cases he : i = e
  · rw [he];exact (mem_bases.mp hz).1
  have ht := h i hi
  rw [splice] at ht
  simpa only [Function.update_of_ne he] using ht

theorem reset_mask (q : ℝ) (e : Joint R m n) (v : Raw R m n → ℂ)
    (S : Finset (Joint R m n)) :
    masked (reset q e v) S ≤ (1+leakage m q)*masked v (insert e S) := by
  let P (z : Raw R m n) := restOn z.1 S
  have hs : masked (reset q e v) S =
      masked v (insert e S) +
      ∑ z with P z ∧ z.1 e ≠ idle m, ‖reset q e v z‖^2 := by
    rw [masked,masked,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    have he : restOn z.1 (insert e S) ↔ z.1 e = idle m ∧ P z := forall_mem_insert e S (fun i => z.1 i = idle m)
    by_cases hp : P z <;> by_cases hi : z.1 e = idle m <;>
      simp only [he,show restOn z.1 S = P z from rfl,hp,hi,ne_eq,reset] <;> simp
  rw [hs,reset_nonidle,add_mul,one_mul,add_le_add_iff_left]
  rw [leakage,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun s _ => ?_
  unfold masked
  rw [mul_sum,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,mask_splice S e z (mem_filter.mp hz).1 s (mem_filter.mp hz).2⟩

theorem two_norm (z w : ℂ) : ‖z‖^2 ≤ 2*‖z-w‖^2+2*‖w‖^2 := by
  have h : ‖z‖ ≤ ‖z-w‖+‖w‖ := by simpa using norm_add_le (z-w) w
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖z-w‖-‖w‖)]

theorem hot_mass (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ) :
    ∑ z : Raw R m n with z.1 e ≠ idle m, ‖v z‖^2 ≤
      2*(expense m*paid hq e v) + 2*(leakage m q * Lower.mass v) := by
  have ht : (∑ z : Raw R m n with z.1 e ≠ idle m, ‖reset q e v z‖^2) ≤
      leakage m q * Lower.mass v := by
    have he := reset_nonidle e q v (fun _ => True)
    simp only [true_and,if_true] at he
    rw [he,sum_const,card_univ,nsmul_eq_mul,← mul_sum,leakage,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sq_nonneg _)) (by positivity)
  apply (sum_le_sum (fun z _ => two_norm (v z) (reset q e v z))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ht (by norm_num))
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
    (reset_cost e v hq)

end JointAreaLaws.Clock
