import JointAreaLaws.Lower.Walk
import Mathlib.Data.Nat.Choose.Bounds

/-!
Uniform pointwise estimate for the binary exchange walk started from any
half-filled configuration. Normalizing each containment test by its
equilibrium probability makes its recursion a convex combination.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Real Finset

def density (m r : ℕ) : ℝ := (m.descFactorial r:ℝ) / (2*m).descFactorial r

theorem density_pos {m r : ℕ} (h : r ≤ m) : 0 < density m r :=
  div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))

@[simp] theorem density_zero (m : ℕ) : density m 0 = 1 := by simp [density]

theorem density_half (m : ℕ) : density m m = 1 / (Nat.choose (2*m) m : ℝ) := by
  unfold density
  rw [Nat.descFactorial_self,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hp : (0:ℝ) < m.factorial := by positivity
  rw [← mul_div_mul_left (1:ℝ) (Nat.choose (2*m) m) hp.ne',mul_one]

theorem density_step {m r : ℕ} (h : r < m) :
    ((2*m:ℝ)-r)*density m (r+1) = ((m:ℝ)-r)*density m r := by
  unfold density
  have he : 0 < (2*(m:ℝ)-r) := by
    have : (r:ℝ) < m := by exact_mod_cast h
    linarith
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub h.le,Nat.cast_sub (by omega : r ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem density_initial {m r : ℕ} (h : r ≤ m) : 1 ≤ density m r * (16:ℝ)^r := by
  by_cases hr : 2*r ≤ m
  · induction r with
    | zero => simp
    | succ r ih =>
      have e := density_step (show r < m by omega)
      have hl : density m r ≤ density m (r+1)*16 := by
        have h' : (2:ℝ)*(r+1) ≤ m := by exact_mod_cast hr
        apply le_of_mul_le_mul_left _ (by linarith : 0 < (m:ℝ)-r)
        nlinarith [density_pos h]
      rw [pow_succ, ← mul_assoc,mul_right_comm]
      exact (ih (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  · have hp : density m m ≤ density m r := by
      suffices ∀ k, r ≤ k → k ≤ m → density m k ≤ density m r from this _ h le_rfl
      intro k hk
      induction k,hk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih =>
        intro h'
        have he := density_step (show k < m by omega)
        apply le_trans _ (ih (by omega))
        apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*m-k by
          have : (k:ℝ)<m := by exact_mod_cast Nat.lt_of_succ_le h'
          linarith)
        rw [he]
        exact mul_le_mul_of_nonneg_right (by linarith) (density_pos (by omega)).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))
    rw [density_half, one_div, inv_mul_eq_div,one_le_div (by
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    have h₁ := Nat.choose_le_two_pow (2*m) m
    have h₂ : 2^(2*m) ≤ (16:ℕ)^r := by
      rw [show 16 = (2:ℕ)^4 by norm_num,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h₁.trans h₂

private theorem tangent (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (r : ℕ) :
    x^(r+1) - (r+1:ℝ)*(x-y)*x^r ≤ y^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he := mul_le_mul_of_nonneg_left ih (hy.trans hyx)
    have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx (r+1)) (sub_nonneg.mpr hyx)
    rw [Nat.cast_succ]
    simp only [pow_succ] at he hk ⊢
    linarith

theorem walk_barrier {m r : ℕ} (h : r < m) {δ a : ℝ} (hd : 0 ≤ δ)
    (hd' : δ * (2*m:ℝ) ≤ 1) (ha : 0 ≤ a) :
    (1-2*δ*(r+1:ℝ)*(2*m-r))* (density m (r+1)*(1+a)^(r+1)) +
      2*δ*(m-(r:ℝ))*((r+1:ℝ) * (density m r*(1+a)^r)) ≤
      density m (r+1)*(1+a*(1-δ*(2*m:ℝ)))^(r+1) := by
  have h₁ : (r:ℝ) < m := by exact_mod_cast h
  have h₂ := density_pos (show r+1 ≤ m by omega)
  have h₃ := tangent (1+a) (1+a*(1-δ*(2*m:ℝ))) (by nlinarith) (by
    nlinarith [show 0 ≤ a*(δ*(2*m:ℝ)) by positivity]) r
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ h₂.le)
  have e := density_step h
  have ht : 0 ≤ 2*δ*(r+1:ℝ)*((m:ℝ)-r)*density m (r+1)*a*(1+a)^r :=
    by have hp := sub_pos.mpr h₁; positivity
  rw [pow_succ]
  linarith [congrArg (fun t => 2*δ*(r+1:ℝ)*(1+a)^r*t) e]

variable {I : Type} [DecidableEq I] {J U S : Finset I} {m : ℕ} {δ : ℝ}

theorem walk_probability (hj : J.card = 2*m) (hu : U ⊆ J) (hm : U.card = m)
    (hd : 0 ≤ δ) (hd' : 2*δ*(J.card:ℝ)^2 ≤ 1) (n : ℕ) (hs : S ⊆ J) (h : S.card ≤ m) :
    (walk J δ)^[n] (hit S) U ≤ density m S.card * (1 + 15*(1-δ*(2*m:ℝ))^n)^S.card := by
  have hδ : δ*(2*m:ℝ) ≤ 1 := by
    rw [hj,Nat.cast_mul,Nat.cast_ofNat] at hd'
    by_cases e : m = 0
    · simp [e]
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    nlinarith [mul_le_mul_of_nonneg_left (show (2*m:ℝ) ≤ 2*(2*m:ℝ)^2 by nlinarith) hd]
  induction n generalizing S with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,mul_one,show (1:ℝ)+15 = 16 by norm_num]
    apply le_trans _ (density_initial h)
    unfold hit; split <;> norm_num
  | succ n ih =>
    rw [iterate_hit hs hu hm]
    cases e : S.card with
    | zero =>
      have he : S = ∅ := card_eq_zero.mp e
      subst S
      simpa using ih (empty_subset J) (Nat.zero_le m)
    | succ r =>
      have hr : r < m := by omega
      let a := 15*(1-δ*(2*m:ℝ))^n
      have ha : 0 ≤ a := by have := sub_nonneg.mpr hδ; unfold a; positivity
      have hi : ∑ i ∈ S, (walk J δ)^[n] (hit (S.erase i)) U ≤
          (r+1:ℝ) * (density m r*(1+a)^r) := by
        calc
          _ ≤ ∑ _i ∈ S, density m r * (1+a)^r := by
            refine sum_le_sum fun i hi => ?_
            have hk : (S.erase i).card = r := by rw [card_erase_of_mem hi,e];rfl
            have he := ih ((erase_subset _ _).trans hs) (show (S.erase i).card ≤ m by omega)
            rw [hk] at he; exact he
          _ = _ := by rw [sum_const,nsmul_eq_mul,e,Nat.cast_succ]
      have hstep := ih hs h
      rw [e] at hstep
      rw [hj,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ,
        show 2*(m:ℝ) - (r+1:ℝ) + 1 = 2*m-r by ring,
        show (m:ℝ) - (r+1:ℝ) + 1 = m-r by ring, pow_succ (1-δ*(2*m:ℝ)), ← mul_assoc 15]
      have h₁ : (r:ℝ)+1 ≤ m := by exact_mod_cast hr
      have h₂ : 0 ≤ 1-2*δ*(r+1:ℝ)*(2*m-r) := by
        rw [hj,Nat.cast_mul,Nat.cast_ofNat,sq] at hd'
        apply sub_nonneg.mpr
        rw [mul_assoc (2*δ)]
        apply le_trans _ hd'
        gcongr <;> linarith
      exact (add_le_add (mul_le_mul_of_nonneg_left hstep h₂)
        (mul_le_mul_of_nonneg_left hi (by have : 0 ≤ (m:ℝ)-r := by linarith
                                          positivity))).trans (walk_barrier hr hd hδ ha)

end JointAreaLaws.Lower
