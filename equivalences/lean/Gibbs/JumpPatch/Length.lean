import Gibbs.JumpPatch.Tune

/-! # A squared polynomial radius absorbs the interpolation price -/
noncomputable section
open Real Finset Filter
namespace Gibbs.JumpPatch
open GramLine Direct Sandwich
open Iteration (power power_pos)
variable {d R n s k r p : ℕ} {a b u Q C c J D ε δ t T e : ℝ}


def fee (d R : ℕ) (J D : ℝ) := base (Rows.width d R J) D
def spanAt (d R s : ℕ) (J D : ℝ) := exponent d R J (fee d R J D) * (s:ℝ)^((d+1)*2)
def height (d R s : ℕ) (J D δ C c : ℝ) :=
  knob (Resolvent.scale d R s J δ C c) (spanAt d R s J D)

lemma height_nonneg (d R s : ℕ) (J D : ℝ) (a : 0 ≤ δ) (f : 0 < C) (c : ℝ) :
    0 ≤ height d R s J D δ C c :=
  knob_nonneg (Resolvent.scale_pos d R s J a f c).le _

lemma polynomial (p : ℕ) (g : 1 ≤ s) (Q : ℝ) :
    let T := Q*(s:ℝ)^p
    24*T^2+2+2*T ≤ (25*Q^2+3)*(((s^2:ℕ):ℝ)^p) := by
  dsimp
  rw [Nat.cast_pow,←pow_mul,Nat.mul_comm 2,pow_mul]
  have k := one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.mpr g : (1:ℝ) ≤ s) (n:=p)) (n:=2)
  nlinarith [sq_nonneg (Q * (s:ℝ)^p - 1)]

lemma wide_square (g : Wide d k) : Wide d (2*k) :=
  ⟨by have := g.1; omega, g.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) (power_pos _).le)⟩

lemma large_square (g : Wide d k) (q : 0 < a) (Q : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ r : ℕ, s^(2*k) ≤ r →
      (25*Q^2+3)*(((s^2:ℕ):ℝ)^((d+1)*2)) ≤ a*(r:ℝ)^power d := by
  obtain ⟨N,y⟩ := eventually_atTop.mp (g.dominate q (25*Q^2+3))
  filter_upwards [eventually_ge_atTop N] with s z r v
  rw [pow_mul] at v
  exact y (s^2) (z.trans (Nat.le_self_pow (by norm_num) _)) r v

end Gibbs.JumpPatch
