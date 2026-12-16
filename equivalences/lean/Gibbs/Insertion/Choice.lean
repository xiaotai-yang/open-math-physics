import Gibbs.Insertion.Parameters

/-! # A uniform single-insertion bound at every sufficiently large scale -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Filter
variable {ρ β : ℝ}

def radius (J : ℝ) (n : ℕ) := (J+1)/2^n
lemma radius_pos (j : 0 ≤ J) (n : ℕ) : 0 < radius J n := by unfold radius; positivity

lemma ready (d R : ℕ) (j : 0 ≤ J) :
    ∀ᶠ n : ℕ in atTop, R ≤ n ∧ 1 ≤ n ∧ radius J n ≤ 1 ∧
    ∃ ρ : ℝ, Short d R (J+1) ρ ∧
      Adequate d n R (J+1) (radius J n) ρ (2^n) (n:ℝ)⁻¹ := by
  have p : 0 < J+1 := by positivity
  have h := multiplier_pos d R
  obtain ⟨ρ,g⟩ := short_exists d R p.le
  have y := g.pos
  obtain ⟨N,z⟩ := exists_nat_gt (36*(2*2^d+1)/ρ^2)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1,eventually_ge_atTop N,
    pow_two 0 p,growth_cost d (show 0 < 16*multiplier d R*(J+1) by positivity)]
    with n e f k x l
  have a : 36*(2*2^d+1) ≤ ρ^2*n := by
    rw [mul_comm (ρ^2)]
    exact (div_le_iff₀ (by positivity)).mp (z.le.trans (Nat.cast_le.mpr k))
  rw [pow_zero,mul_one] at x
  exact ⟨e,f,div_le_one_of_le₀ x (by positivity),ρ,g,by positivity,by positivity,
    fun _ b => top f b,spread_budget f l a,slope_budget f p l⟩

lemma at_scale {D V : Interaction d} (h : HermitianOn Λ D) (r : RangeOn Λ D R)
    (i : Incident Λ D J) (j : 0 ≤ J) (v : RangeOn Λ V R)
    (e : Incident Λ V (radius J n)) (x : R ≤ n) (y : 1 ≤ n) (l : radius J n ≤ 1)
    (w : Short d R (J+1) ρ) : Control (total Λ D+total Λ V) n R (J+1) (radius J n) ρ :=
  control h r i v e (radius_pos j _).le l j x (by
    rw [radius,mul_div_cancel₀ _ (show (2:ℝ)^n ≠ 0 by positivity)]) y w

end Gibbs.Insertion

