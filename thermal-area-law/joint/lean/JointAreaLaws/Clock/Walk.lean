import JointAreaLaws.Clock.Slices

/-! Poincaré comparison along each reversible program, using only
the directed differences that are present in the Hamiltonian. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Tree Lower Real
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

def distSq {A : Type} (s : Finset A) (f g : A → ℂ) := ∑ x ∈ s,‖f x - g x‖^2

theorem distSymm {A : Type} (s : Finset A) (f g : A → ℂ) :
    distSq s f g = distSq s g f := sum_congr rfl fun _ _ => by rw [norm_sub_rev]

theorem distStep {A : Type} {s : Finset A} {f g h : A → ℂ} {a P : ℝ}
    (ha : 0 < a) (h₁ : distSq s f g ≤ a^2*P) (h₂ : distSq s g h ≤ P) :
    distSq s f h ≤ (a+1)^2*P := by
  have he (x : A) :
      a*‖f x - h x‖^2 ≤ (a+1)*(a*‖g x-h x‖^2+‖f x-g x‖^2) := by
    have ht := Core.weighted_square (f x-h x) (f x-g x) ha.le
    rwa [sub_sub_sub_cancel_left] at ht
  have ht := sum_le_sum (s := s) (fun x _ => he x)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ ha
  unfold distSq at *
  apply ht.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂ ha.le) h₁)
    (by linarith : 0 ≤ a+1)).trans_eq (by ring)

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}
  (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ)

def sample (e : Joint R m n) (v : Raw R m n → ℂ) (s : Stage m) :=
  v ∘ splice e (showStage s)

theorem cost_start (b : Branch) :
    distSq (bases e) ((q:ℂ) • v) (sample e v (b,0,false)) ≤ paid hq e v := by
  apply le_trans _ (slice_step hq e v (.begin b) _ (Subset.refl _) (fun _ _ he => by cases he))
  apply le_of_eq
  refine sum_congr rfl fun z hz => ?_
  rw [Cmd.fromClock,splice_back hz]
  simp only [Cmd.leftCoeff,Cmd.rightCoeff,Cmd.arm,if_true,reduceCtorEq,if_false,
    Complex.ofReal_one,one_mul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem cost_gate (b : Branch) (i : Pos m) :
    distSq (bases e) (sample e v (b,i,false)) (sample e v (b,i,true)) ≤ paid hq e v := by
  have he := slice_step hq e v (.fire b i) _ (Subset.refl _) (fun _ _ he => by cases he)
  simp only [Cmd.leftCoeff,Cmd.rightCoeff,Cmd.arm,Bool.false_eq_true,if_false,reduceCtorEq,
    Complex.ofReal_one,one_mul] at he
  exact he

theorem cost_advance (b : Branch) (i : Fin m) :
    distSq (bases e) (sample e v (b,i.castSucc,true)) (sample e v (b,i.succ,false)) ≤
      paid hq e v := by
  have he := slice_step hq e v (.next b i) _ (Subset.refl _) (fun _ _ he => by cases he)
  simp only [Cmd.leftCoeff,Cmd.rightCoeff,Cmd.arm,Bool.false_eq_true,if_false,reduceCtorEq,
    Complex.ofReal_one,one_mul] at he
  exact he

theorem prior_cost (b : Branch) (i : Pos m) :
    distSq (bases e) ((q:ℂ) • v) (sample e v (b,i,false)) ≤
      (2*(i.val:ℝ)+1)^2*paid hq e v := by
  induction i using Fin.induction with
  | zero => simpa only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_add,one_pow,one_mul] using
      cost_start hq e v b
  | succ j ih =>
    have h := distStep (by positivity) ih (cost_gate hq e v b j.castSucc)
    apply (distStep (by positivity) h (cost_advance hq e v b j)).trans_eq
    rw [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one];ring

def length (m : ℕ) : ℝ := 2*((m:ℝ)+1)
theorem length_pos (m : ℕ) : 0 < length m := by unfold length;positivity
theorem length_one (m : ℕ) : 1 ≤ length m := by unfold length;linarith [Nat.cast_nonneg (α := ℝ) m]

theorem walk_cost (s : Stage m) :
    distSq (bases e) ((q:ℂ) • v) (sample e v s) ≤ length m^2*paid hq e v := by
  obtain ⟨b,i,a⟩ := s
  have he := prior_cost hq e v b i
  have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have ht := paid_nn hq e v
  cases a
  · exact he.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by unfold length;linarith) _) ht)
  exact (distStep (by positivity) he (cost_gate hq e v b i)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by unfold length;linarith) _) ht)

end JointAreaLaws.Clock
