import Magnets.Ward.Annulus

/-!
# Three real cutoffs on the square lattice

Integer ramps give range and slope bounds including all corner cases.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}

def rad (x y : Site 2) := Gibbs.radius (singleton_nonempty x) y

lemma nearby : rad x y ≤ t ↔ Near t x y := by
  constructor
  · intro g
    obtain ⟨z,i,h⟩ := radius_spec (singleton_nonempty x) y
    rw [mem_singleton.mp i] at h
    exact h.mono g
  exact radius_le (singleton_nonempty x) (mem_singleton_self x)

lemma rad_symm (x y : Site 2) : rad x y = rad y x :=
  le_antisymm (nearby.mpr (nearby.mp le_rfl).symm) (nearby.mpr (nearby.mp le_rfl).symm)

lemma rad_diff (o : Site 2) (h : Near r x y) : rad o y ≤ rad o x + r :=
  radius_triangle _ h

lemma rad_zero (x y : Site 2) : rad 0 (y-x) = rad x y := by
  have a (n) : rad 0 (y-x) ≤ n ↔ rad x y ≤ n := by
    rw [nearby,nearby]
    simp only [Near,Pi.zero_apply,Pi.sub_apply]
    exact forall_congr' fun _ => by omega
  exact le_antisymm ((a _).mpr le_rfl) ((a _).mp le_rfl)

lemma ramp_control {a b : ℕ} (p : 0 < n) (l : a ≤ b+r) (h : b ≤ a+r) :
    |(a:ℝ)*invs n - b*invs n| ≤ invs n*r := by
  have y : (a:ℝ) ≤ (b:ℝ)+r := by exact_mod_cast l
  have z : (b:ℝ) ≤ (a:ℝ)+r := by exact_mod_cast h
  rw [←sub_mul,abs_mul,abs_of_pos (invs_pos p),mul_comm (invs n)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (invs_pos p).le

def tent (t : ℕ) (a y : Site 2) : ℝ := ((t-rad a y : ℕ):ℝ)*invs t
def ridge (o : Site 2) (n : ℕ) (x : Site 2) := min n (4*n-rad o x)
def cap (o : Site 2) (n : ℕ) (x : Site 2) : ℝ :=
  (min n (min (rad o x - 2*n) (5*n - rad o x)) : ℕ) * invs n
def macroSpin (o : Site 2) (n : ℕ) : Profile :=
  fun x => ((ridge o n x:ℝ)*invs n:ℝ)

lemma ramp_unit {k : ℕ} (p : 0 < n) (j : k ≤ n) : (k:ℝ)*invs n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (by positivity) (invs_pos p).le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) (invs_pos p).le).trans_eq
      ((mul_comm _ _).trans (invs_cancel p))⟩

lemma tent_unit (p : 0 < t) (a x : Site 2) : tent t a x ∈ Set.Icc (0:ℝ) 1 :=
  ramp_unit p (Nat.sub_le _ _)

lemma cap_unit (p : 0 < n) (o x : Site 2) : cap o n x ∈ Set.Icc (0:ℝ) 1 :=
  ramp_unit p (min_le_left _ _)

lemma tent_lip (p : 0 < t) (a : Site 2) (k : Near r x y) :
    |tent t a y - tent t a x| ≤ invs t*r := by
  have i := rad_diff a k
  have j := rad_diff a k.symm
  exact ramp_control p (by omega) (by omega)

lemma cap_lip (p : 0 < n) (o : Site 2) (k : Near r x y) :
    |cap o n y - cap o n x| ≤ invs n*r := by
  have i := rad_diff o k
  have j := rad_diff o k.symm
  unfold cap
  apply ramp_control p <;> omega

lemma ridge_lip (p : 0 < t) (o : Site 2) (n : ℕ) (k : Near r x y) :
    |ridge o n y*invs t - ridge o n x*invs t| ≤ invs t*r := by
  have i := rad_diff o k
  have j := rad_diff o k.symm
  unfold ridge
  apply ramp_control p <;> omega

lemma tent_zero (m : a ∉ ball x t) : tent t a x = 0 := by
  have q : ¬rad x a ≤ t := fun v => m (mem_ball.mpr (nearby.mp v))
  rw [tent,rad_symm,Nat.sub_eq_zero_of_le (le_of_not_ge q),Nat.cast_zero,zero_mul]

end Magnets.Ward
