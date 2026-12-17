import Magnets.AxisOrder.Duhamel

/-! # Comparison with a scalar power along the heat flow -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

variable {F : Frame μ} {G T U : Op μ} {n D : ℕ} {s : ℝ}

def profile (q a s : ℝ) := q + exp (-a*s)

lemma profile_bound (a s : ℝ) : q ≤ profile q a s := le_add_of_nonneg_right (exp_nonneg _)

def slope (q a : ℝ) (n : ℕ) (s : ℝ) :=
  (n:ℝ) * (profile q a s)^(n-1) * (exp (-a*s)* -a)

lemma profile_deriv (q a : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun r => profile q a r ^ n) (slope q a n s) s := by
  have h := (((hasDerivAt_id' s).const_mul (-a)).exp.const_add q).pow n
  simpa only [Pi.pow_apply,mul_one,profile,slope] using h

lemma slope_ge (u : 0 ≤ q) (v : 0 ≤ a) (n : ℕ) (s : ℝ) :
    -(a*n)*(profile q a s)^n ≤ slope q a n s := by
  have z := u.trans (profile_bound a s)
  cases n with
  | zero => simp [slope]
  | succ n =>
    rw [slope,Nat.succ_sub_one,pow_succ]
    have h : exp (-a*s) ≤ profile q a s := le_add_of_nonneg_left u
    linarith only [mul_le_mul_of_nonneg_left h (show
      0 ≤ a*(↑(n+1:ℕ):ℝ)*(profile q a s)^n by positivity)]

def Dominates (F : Frame μ) (H P : Op μ) (q a : ℝ) (n : ℕ) : Prop :=
  ∀ {s : ℝ}, 0 ≤ s → ∀ {B}, Bright F B →
    tr (P * heat H s * B) ≤ (profile q a s)^n * tr (heat H s * B)

lemma compare (b : Bright F G) (c : Commute P G) (h : H = G + T) (w : Pos (1 - P))
    (u : 0 ≤ q) (e : ∀ {s : ℝ}, 0 ≤ s → ∀ {Y}, Bright F Y →
      tr (P*T*heat H s*Y) ≤ slope q a n s * tr (heat H s * Y) +
        (profile q a s)^n * tr (T*heat H s*Y)) :
    Dominates F H P q a n := by
  intro t v B m
  let X := fun s => heat H s
  let Y := fun s => B * heat G (t-s)
  let f := fun s => profile q a s ^ n * tr (X s * B * heat G (t-s)) -
    tr (P * X s * B * heat G (t-s))
  let k := fun s => slope q a n s * tr (X s * Y s) +
    profile q a s ^ n * tr (T * X s * Y s) - tr (P*T*X s*Y s)
  have d (s) : HasDerivAt f (k s) s := by
    have y := passage (Commute.one_left G) h B t s
    simp only [one_mul] at y
    have r := ((profile_deriv q a n s).mul y).sub (passage c h B t s)
    simpa only [f,k,X,Y,Pi.mul_apply,Pi.sub_apply,Matrix.mul_assoc] using r
  have g (s) (j : s ∈ Set.Icc 0 t) : 0 ≤ k s :=
    sub_nonneg.mpr (e j.1 (m.mul (b.heat (sub_nonneg.mpr j.2))))
  have o : 0 ≤ f 0 := by
    have l := m.mul (b.heat v)
    have z : 1 ≤ profile q a 0 := by simp [profile,u]
    simp only [f,X,heat_zero,one_mul,mul_one,sub_zero,sub_nonneg]
    have r := tr_mono w l.direct
    rw [one_mul] at r
    simpa only [Matrix.mul_assoc,one_mul] using r.trans
      (le_mul_of_one_le_left l.trace (one_le_pow₀ z))
  simpa only [f,sub_self,heat_zero,mul_one,sub_nonneg,X] using positive_change v d g o

end Magnets.AxisOrder
