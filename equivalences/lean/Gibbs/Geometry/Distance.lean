import Gibbs.Geometry.Cubes
import Gibbs.Analysis.Absorb
import Mathlib.Algebra.Ring.GeomSum

/-!
# Distance to a set and summation of exponential tails

All neighborhoods are counted in the ambient lattice before clipping.
The constants are independent of the size and shape of the finite volume.
-/
noncomputable section
open Finset Real
namespace Gibbs
variable {d : ℕ} {Λ X I : Region d} {r : ℕ} {x y : Site d}

lemma exists_near (x y : Site d) : ∃ r, Near r x y := by
  let f (i : Fin d) := (y i - x i).natAbs
  refine ⟨univ.sup f, fun i => ?_⟩
  have p : (y i - x i).natAbs ≤ univ.sup f := le_sup (f := f) (mem_univ i)
  omega

lemma exists_hood (h : I.Nonempty) (x : Site d) : ∃ r, ∃ y ∈ I, Near r y x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨r,k⟩ := exists_near y x
  exact ⟨r,y,hy,k⟩

def radius (h : I.Nonempty) (x : Site d) : ℕ := by
  classical
  exact Nat.find (exists_hood h x)

lemma radius_spec (h : I.Nonempty) (x : Site d) : ∃ y ∈ I, Near (radius h x) y x := by
  classical
  exact Nat.find_spec (exists_hood h x)

lemma radius_le (h : I.Nonempty) (hy : y ∈ I) (k : Near r y x) : radius h x ≤ r := by
  classical
  exact Nat.find_min' (exists_hood h x) ⟨y,hy,k⟩

lemma radius_self (h : I.Nonempty) (hx : x ∈ I) : radius h x = 0 :=
  Nat.eq_zero_of_le_zero (radius_le h hx (near_self x 0))

lemma radius_triangle (h : I.Nonempty) (k : Near r x y) :
    radius h y ≤ radius h x + r := by
  obtain ⟨a,ha,p⟩ := radius_spec h x
  exact radius_le h ha (p.trans k)

lemma radius_iff (h : I.Nonempty) (hx : x ∈ Λ) :
    radius h x ≤ r ↔ x ∈ hood Λ I r := by
  constructor
  · intro k
    obtain ⟨y,hy,p⟩ := radius_spec h x
    exact mem_hood.mpr ⟨hx,y,hy,p.mono k⟩
  · intro k
    obtain ⟨_,y,hy,p⟩ := mem_hood.mp k
    exact radius_le h hy p

lemma hood_all (Λ : Region d) (h : I.Nonempty) :
    ∃ n, ∀ r ≥ n, hood Λ I r = Λ := by
  refine ⟨Λ.sup (radius h), fun r hr => Subset.antisymm hood_sub fun x hx => ?_⟩
  exact (radius_iff h hx).mp ((le_sup hx).trans hr)

def decay (a : ℝ) (h : I.Nonempty) (x : Site d) : ℝ := exp (-a * radius h x)

lemma decay_pos (a : ℝ) (h : I.Nonempty) (x : Site d) : 0 < decay a h x := exp_pos _

lemma decay_self (a : ℝ) (h : I.Nonempty) (hx : x ∈ I) : decay a h x = 1 := by
  simp [decay, radius_self h hx]

lemma decay_ratio {a : ℝ} (ha : 0 ≤ a) (h : I.Nonempty) (k : Near r x y) :
    decay a h y ≤ exp (a * r) * decay a h x := by
  rw [decay, decay, ← exp_add, exp_le_exp]
  have t : (radius h x : ℝ) ≤ radius h y + (r : ℝ) := by
    exact_mod_cast radius_triangle h k.symm
  linarith [mul_le_mul_of_nonneg_left t ha]

def vol (d r : ℕ) : ℝ := (1 + 2 * (r:ℝ)) ^ d

lemma vol_pos (d r : ℕ) : 0 < vol d r := by unfold vol; positivity

lemma vol_cast (d r : ℕ) : ((2*r+1:ℕ)^d : ℕ) = vol d r := by
  unfold vol
  rw [add_comm]
  norm_cast

lemma vol_hood (Λ X : Region d) (r : ℕ) :
    ((hood Λ X r).card : ℝ) ≤ X.card * vol d r := by
  rw [← vol_cast]; exact_mod_cast hood_card Λ X r

theorem vol_series (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ n ∈ range N, vol d n * exp (-a * n) ≤ C := by
  obtain ⟨K,hK,k⟩ := poly_exp d (show (0 : ℝ) ≤ 2 by norm_num) ha
  let q := exp (-(a/2))
  have hq : 0 < 1-q := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨K * (1/(1-q)), by positivity, fun N => ?_⟩
  calc
    _ ≤ ∑ n ∈ range N, K * q ^ n := by
      apply sum_le_sum
      intro n _
      unfold q
      rw [← exp_nat_mul, mul_comm (n:ℝ)]
      exact k n (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr ?_) hK.le
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg (exp_nonneg _) _)

end Gibbs
