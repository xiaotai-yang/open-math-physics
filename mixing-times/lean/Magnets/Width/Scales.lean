import Magnets.Width.Surface

/-! # The two spatial scales in a logarithmic component -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}
variable {L N : ℝ}


def surface (d : ℕ) (L : ℝ) := L ^ (((d-1:ℕ):ℝ)/d)
def lengthScale (d : ℕ) (L : ℝ) := L ^ ((1:ℝ)/d)

lemma surface_one (d : ℕ) (p : 1 ≤ L) : 1 ≤ surface d L :=
  one_le_rpow p (by positivity)
lemma length_one (d : ℕ) (p : 1 ≤ L) : 1 ≤ lengthScale d L :=
  one_le_rpow p (by positivity)

lemma surface_pow (d : ℕ) (p : 0 ≤ L) :
    (lengthScale (d+1) L)^d = surface (d+1) L := by
  rw [surface,lengthScale,← rpow_mul_natCast p,Nat.add_sub_cancel]
  congr 1
  ring

lemma surface_mul (d : ℕ) (p : 0 ≤ L) :
    surface (d+1) L * lengthScale (d+1) L = L := by
  rw [← surface_pow d p,← pow_succ,lengthScale,←rpow_mul_natCast p,
    one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]

lemma surface_sq (h : 2 ≤ d) (p : 1 ≤ L) : L ≤ (surface d L)^2 := by
  have q : (2:ℝ) ≤ d := by exact_mod_cast h
  nth_rw 1 [← Real.rpow_one L]
  rw [surface,← rpow_mul_natCast (zero_le_one.trans p),Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one,Nat.cast_ofNat,div_mul_eq_mul_div]
  apply rpow_le_rpow_of_exponent_le p
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma surface_two (L : ℝ) : surface 2 L = √L := by
  norm_num [surface,sqrt_eq_rpow]

def slope (d : ℕ) (m : ℝ) := (2^(d-1)+(d:ℝ)*m)*Grid.degree d

lemma slope_pos (d : ℕ) (k : 0 ≤ m) : 0 ≤ slope d m := by unfold slope;positivity

lemma surface_width (u : 1 ≤ d) (a : 1 ≤ L) (_k : 0 ≤ m)
    (e : (Λ.card:ℝ) ≤ m*L) (h : E ⊆ axial Λ) :
    Width Λ E (slope d m * surface d L) := by
  obtain _ | d := d
  · omega
  let y := lengthScale (d+1) L
  have q : 1 ≤ y := length_one _ a
  have q' := zero_lt_one.trans_le q
  let n := ⌈y⌉₊
  have v : (n:ℝ) ≤ 2*y := by linarith [show (n:ℝ) < y+1 from Nat.ceil_lt_add_one q'.le]
  obtain ⟨b,p,t⟩ := Grid.grid_width (show 0 < n from Nat.ceil_pos.mpr q') Λ
  have c : (b:ℝ) ≤ (↑(d+1:ℕ):ℝ)*m*surface (d+1) L := by
    apply le_of_mul_le_mul_right _ q'
    rw [mul_assoc _ (surface _ _),show y = lengthScale _ L from rfl,surface_mul d (by linarith)]
    refine (mul_le_mul_of_nonneg_left (Nat.le_ceil y) (Nat.cast_nonneg b)).trans ?_
    have f : (b:ℝ) * n ≤ (↑(d+1:ℕ):ℝ) * Λ.card := by exact_mod_cast p
    exact f.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  have w := pow_le_pow_left₀ (Nat.cast_nonneg _) v d
  rw [mul_pow,show y = lengthScale _ L from rfl,surface_pow d (by linarith)] at w
  apply t.mono h
  rw [slope,Nat.add_sub_cancel]
  push_cast at c ⊢
  exact (mul_le_mul_of_nonneg_right (add_le_add w c)
    (Nat.cast_nonneg (Grid.degree (d+1)))).trans_eq (by ring)

end Magnets
