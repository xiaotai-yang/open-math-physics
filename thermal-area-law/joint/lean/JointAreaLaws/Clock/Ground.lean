import JointAreaLaws.Clock.Trial

/-! All of the clock penalties and transition energies vanish on the
trial isometry. The trial preserves the norm up to a common clock factor. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Real Tree Lower
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}
  (hq : |q| ≤ 1) (f : (Address R m → Bool) → ℂ)

theorem initial_step {y : World R m n} {e : Joint R m n} (hy : compatible y)
    (hf : free y e) (g : Cmd m) (x : Memory R m n)
    (ht : g = .finish → rawGuard e x.1) :
    (g.leftCoeff q:ℂ)*initial q n f (Function.update y e g.fromClock,x) =
    (g.rightCoeff e.2:ℂ)*initial q n f (Function.update y e g.toClock,g.action e x) := by
  obtain ⟨ha,hb⟩ := initial_edge f e g ht
  simp only [initial,ha,hb]
  rw [← mul_assoc,← Complex.ofReal_mul,balance hy hf]
  split <;> ring

def prepared (q : ℝ) (n : ℕ) (f : (Address R m → Bool) → ℂ) :=
  initial q n f ∘ (encode R m n).symm

theorem prepared_ok {z : Raw R m n} (h : prepared q n f z ≠ 0) : compatible z.1 :=
  (initial_in q f (z := (encode R m n).symm z) h).1

theorem step_zero (e : Joint R m n) (g : Cmd m) :
    form (g.instruction q hq e).term (prepared q n f) = 0 := by
  apply Step.zero_of
  intro z ht
  change (g.leftCoeff q:ℂ)*prepared q n f z =
    (g.rightCoeff e.2:ℂ)*prepared q n f (g.stepPerm e z)
  by_cases h : prepared q n f z ≠ 0 ∨ prepared q n f (g.stepPerm e z) ≠ 0
  · obtain ⟨hy,hf,he⟩ := move_clean (e := e) (g := g) (z := z) ht
      (h.imp (prepared_ok f) (prepared_ok f))
    let x := ((encode R m n).symm z).2
    have hz : atControl z.1 e g.fromClock x = z := by
      rw [atControl,← he,Function.update_eq_self]
      exact (encode R m n).apply_symm_apply z
    have hguard : g = .finish → rawGuard e x.1 := by
      intro hg
      apply atControl_guard hf
      rw [← hg,hz];exact ht
    have hts := atControl_step hf g x
    rw [hz] at hts
    rw [hts,prepared,Function.comp_apply,
      show (encode R m n).symm z = (Function.update z.1 e g.fromClock,x) from
        ((encode R m n).symm_apply_eq.mpr hz.symm),Function.comp_apply,atControl,Equiv.symm_apply_apply]
    exact initial_step f hy hf g x hguard
  push Not at h
  rw [h.1,h.2,mul_zero,mul_zero]

theorem tests_zero (e : Joint R m n) (p : Penalty m) :
    form (filterOp fun z => trigger e z p) (prepared q n f) = 0 := by
  classical
  rw [filter_form]
  apply sum_eq_zero
  intro z _
  split
  · rename_i ht
    obtain ⟨w,rfl⟩ := (encode R m n).surjective z
    have hz : initial q n f w = 0 := of_not_not fun he =>
      initial_good q f he e ⟨p,ht⟩
    simp [prepared,hz]
  rfl

theorem payment_zero (e : Joint R m n) : paid hq e (initial q n f) = 0 := by
  rw [paid,hard,form_sum]
  apply sum_eq_zero
  rintro (p|g) _
  · exact tests_zero f e p
  exact step_zero hq f e g

theorem cost_zero (n : ℕ) : cost hq (initial q n f) = 0 :=
  sum_eq_zero fun e _ => by rw [payment_zero,mul_zero]

theorem initial_mass (q : ℝ) {n : ℕ} (h : 2^m ≤ n+1) :
    Lower.mass (initial q n f) = volume R m n q * Lower.mass f := by
  rw [Lower.mass,Fintype.sum_prod_type,volume,sum_mul]
  apply sum_congr rfl
  intro y _
  simp only [Fintype.sum_prod_type,initial,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    ← mul_sum,sum_ite_eq',mem_univ,if_true]
  exact congrArg (fun a => worldWeight q y ^ 2 * a) (propagate_norm (alphabet m) f h)

end JointAreaLaws.Clock
