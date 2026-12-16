import Gibbs.Contract.Local

/-! # Bound the loss when conjugating a growing ball -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}


open Filter

lemma falling (d p : ℕ) (q : 0 < C) (h : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      Interchange.decay d (2*(2*m)) m C c * (m:ℝ)^p ≤ 1 := by
  have g := poly_profile d (d+p) (show (0:ℝ)<2*C*7^d by positivity) h zero_lt_one
  filter_upwards [eventually_ge_atTop 1,g] with m k l
  have y : (1:ℝ) ≤ m := Nat.one_le_cast.mpr k
  have b : 1+((2*(2*m):ℕ):ℝ) ≤ 7*m := by push_cast; linarith
  have a : 1+((m+2*(2*m)+m:ℕ):ℝ) ≤ 7*m := by push_cast;linarith
  have w (x : ℝ) (v : 0 ≤ x) (u : x ≤ 7*m) :
      profile d C c m * x^d ≤ profile d C c m*(7*m)^d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v u _) (profile_pos d q c m).le
  apply (mul_le_mul_of_nonneg_right (add_le_add (w _ (by positivity) b)
    (w _ (by positivity) a)) (by positivity : 0 ≤ (m:ℝ)^p)).trans
  apply le_trans _ l
  rw [pow_add,mul_pow]
  unfold profile
  exact le_of_eq (by ring)

lemma choose_cost (d p : ℕ) (q : 0 < C) (h : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m ≥ N,
      Interchange.decay d (2*(2*m)) m C c * (m:ℝ)^p ≤ 1 :=
  eventually_atTop.mp ((eventually_ge_atTop 1).and (falling d p q h)) |>.imp
    fun n y => ⟨(y n le_rfl).1,fun m k => (y m k).2⟩

end Gibbs.Contract
