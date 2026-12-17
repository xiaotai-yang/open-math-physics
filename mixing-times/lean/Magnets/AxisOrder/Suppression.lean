import Magnets.AxisOrder.Disturb

/-!
# Exponential suppression for an arbitrary collection of bad walls

The test set need not be connected or separated. The estimate holds
in the presence of any additional factor positive in both bases.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

variable {F : Frame μ} {G T U : Op μ} {n D : ℕ} {s : ℝ}

variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
  {I E : Finset ι} {L J : Finset κ} {j : κ} {w : ℝ}

namespace Model
variable (M : Model F E L D)

theorem bound (h : I ⊆ E) (u : 0 < q) (b : q ≤ 1)
    (v : 0 ≤ a) (k : 2*a ≤ w) (r : 0 ≤ g) (e : 4*g*D ≤ a*q^D) :
    Dominates F (M.all w g) (M.mask I) q a I.card := by
  have t : 0 ≤ w := le_trans (by positivity) k
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have l : M.Smaller I w g q a := fun J m => ih J m (m.1.trans h)
    apply compare (M.part_ok sdiff_subset sdiff_subset t r)
      (M.outside h w g) (M.split h w g) (M.mask_ok _ h) u.le
    intro s p Y y
    have x : Bright F (heat (M.all w g) s) :=
      (M.part_ok (Subset.refl _) (Subset.refl _) t r).heat p
    have z := (x.mul y).trace
    have m := pow_nonneg (u.le.trans (profile_bound a s)) I.card
    have j := M.reward h (M.hit_sub I) t r (x.mul y)
    rw [←Matrix.mul_assoc (M.part _ _ _ _)] at j
    apply (M.expenses h u b r e l p y x).trans
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (slope_ge u.le v _ _) z)
      (mul_le_mul_of_nonneg_left j m))
    linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) m) z)]

theorem suppression (h : I ⊆ E) (u : 0 < q) (b : q ≤ 1)
    (v : log q⁻¹ ≤ a) (k : 2*a ≤ w) (r : 0 ≤ g) (e : 4*g*D ≤ a*q^D) :
    tr (M.mask I * NormedSpace.exp (M.all w g)) ≤
      (2*q)^I.card * tr (NormedSpace.exp (M.all w g)) := by
  have p := (log_nonneg (one_le_inv₀ u |>.mpr b)).trans v
  have t := M.bound h u b p k r e zero_le_one (Bright.one F)
  have f : profile q a 1 ≤ 2*q := by
    rw [log_inv] at v
    rw [profile,mul_one,two_mul]
    exact add_le_add le_rfl ((exp_le_exp.mpr (by linarith : -a ≤ log q)).trans (exp_log u).le)
  have m : Bright F (M.all w g) :=
    M.part_ok (Subset.refl _) (Subset.refl _) (by linarith) r
  have o := ((m.heat zero_le_one).mul (Bright.one F)).trace
  simpa only [heat,Complex.ofReal_one,one_smul,mul_one] using t.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (u.le.trans (profile_bound a 1)) f _) o)

end Model
end Magnets.AxisOrder
