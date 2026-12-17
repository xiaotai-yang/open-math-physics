import Magnets.Width.Sparse

/-!
# Sharp upper scales for all three types of diluted spin systems

The results are deterministic. They ask only for small components in the
independent case and small cross sections in the columnar case.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}
variable {L N : ℝ}

open Grid Islands

theorem sparse_upper (u : 2 ≤ d) (p : 0 ≤ J) (k : 0 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Region d} (q : IsCube Λ)
      {E : Finset (Edge d)} {w : Coupling d} {h : ℝ},
      E ⊆ axial Λ → LocalWeights E w h J → 1 ≤ log Λ.card →
      Sparse Λ E (m * log Λ.card) →
      Upper (magnet q E w h) (exp (C * surface d (log Λ.card))) := by
  obtain ⟨C,c,g⟩ := component_time d 1 p
  have r := load_nonneg d 1 p
  have z := slope_pos d k
  refine ⟨_,overhead_pos c.le r k z,?_⟩
  intro Λ q E w h e a l s
  have b := surface_one d l
  have n := zero_le_one.trans l
  have x := (surface_sq u l).trans (quadratic_exp _ (zero_le_one.trans b))
  have t := g q (fun i y => axial_short Λ _ (e y)) a (mul_nonneg k n)
    (mul_nonneg z (zero_le_one.trans b)) (s.blocks u l k e)
  exact t.mono (absorb c.le r k z (l.trans (log_le_self (by positivity))) b x
    (mul_nonneg k n) (mul_le_mul_of_nonneg_left x k))

theorem thin_upper (d : ℕ) (p : 0 ≤ J) (k : 0 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Region d} (q : IsCube Λ)
      {E : Finset (Edge d)} {w : Coupling d} {h : ℝ},
      E ⊆ axial Λ → LocalWeights E w h J → 1 ≤ log Λ.card →
      Thin Λ E (m * log Λ.card) →
      Upper (magnet q E w h) ((Λ.card:ℝ)^C) := by
  obtain ⟨C,c,g⟩ := component_time d 1 p
  have r := load_nonneg d 1 p
  have z := mul_nonneg k (Nat.cast_nonneg (α:=ℝ) (degree d))
  refine ⟨_,overhead_pos c.le r zero_le_one z,?_⟩
  intro Λ q E w h e a l s
  let N := (Λ.card:ℝ)
  have w₀ : 1 ≤ N := l.trans (log_le_self (by positivity))
  have y := zero_lt_one.trans_le w₀
  have v : N ≤ exp (2*log N) := by rw [← log_le_iff_le_exp y]; linarith
  have x := mul_nonneg k (zero_le_one.trans l)
  have t := g q (fun i b => axial_short Λ _ (e b)) a (Nat.cast_nonneg _)
    (mul_nonneg x (Nat.cast_nonneg _)) (s.blocks e x)
  rw [mul_right_comm m] at t
  rw [Real.rpow_def_of_pos y,mul_comm (log _)]
  exact t.mono (absorb c.le r zero_le_one z w₀ l ((log_le_self y.le).trans v)
    y.le (by rw [one_mul];exact v))

end Magnets
