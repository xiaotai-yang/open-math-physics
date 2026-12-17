import Magnets.Filter.Lower

/-! # Choosing the relative tolerance after fixing the block dimensions and ranges -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Normal
variable (g : Normal D c h R V₀ K ε r M)

open Filter Topology

structure Accurate (K ε : ℝ) (M : ℕ) : Prop where
  reset : rate ε M ≤ 1/2
  expand : rate ε M * (M:ℝ)^2 ≤ 1/2
  entropy : rate ε M * loss K M ^ 2 * 2 ≤ 1/4
  energy : rate ε M * loss K M ^ 2 * (2*tax K M)*(M:ℝ)^2 ≤ 1

lemma tolerance (K : ℝ) (M : ℕ) : ∃ ε, 0 < ε ∧ Accurate K ε M := by
  have f (c : ℝ) {a : ℝ} (p : 0 < a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), rate ε M*c < a := by
    have h : Continuous (fun ε => rate ε M*c) := by unfold rate;fun_prop
    exact (h.continuousWithinAt (x:=0)).eventually
      (gt_mem_nhds (show rate 0 M*c < a by simpa [rate]))
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ Accurate K ε M := by
    filter_upwards [self_mem_nhdsWithin,
      f 1 (by norm_num : (0:ℝ)<1/2),f ((M:ℝ)^2) (by norm_num : (0:ℝ)<1/2),
      f (loss K M ^ 2*2) (by norm_num : (0:ℝ)<1/4),
      f (loss K M ^ 2 * (2 * tax K M)*(M:ℝ)^2) zero_lt_one] with ε l r s t u
    exact ⟨l,by constructor <;> linarith⟩
  exact h.exists

include g

lemma error (p : Accurate K ε M) (ω : State (Bits Λ)) (W : Finset (Edge d)) :
    rate ε M * loss K M ^ 2 * load h ω (hood Q (zone Q W r) r) ≤
      ω.entropy D.gibbs/4 + W.card := by
  have f := rate_nn M g.small
  have x : ((hood Q (zone Q W r) r).card:ℝ) ≤ (M:ℝ)^2 * W.card := by
    have u := (g.space.bound Q (zone Q W r)).trans (Nat.mul_le_mul_right _ (g.space.area Q W))
    rw [mul_assoc,←sq,mul_comm] at u
    exact_mod_cast u
  have e := g.local_energy ω (hood_sub (Λ:=Q) (X:=zone Q W r) (r:=r)) p.reset p.expand
  have s := tax_nn M g.hot
  have k := mul_le_mul_of_nonneg_left e (mul_nonneg f (sq_nonneg (loss K M)))
  have t := mul_le_mul_of_nonneg_left x (show 0 ≤ rate ε M * loss K M ^ 2 * (2 * tax K M)
    by positivity)
  have a := mul_le_mul_of_nonneg_right p.entropy (ω.entropy_nonneg _ D.faithful)
  have y := mul_le_mul_of_nonneg_right p.energy (by positivity : 0 ≤ (W.card:ℝ))
  linarith only [k,t,a,y]

end Normal
end Chiral
end Magnets
