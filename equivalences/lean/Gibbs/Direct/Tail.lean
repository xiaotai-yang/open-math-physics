import Gibbs.Direct.Combination

/-! # An explicit tail for the lifted difference -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}
open Remote
variable {τ : State κ} {X Y : Op (μ × κ)} {η : State (G.V Λ)}
  {P₀ Q₀ : Op (D.V Λ × G.V Λ)}
variable {w : Vacuum (D.pair G)} {C : ℝ} {z : Site d}

def tail (d : ℕ) (C c B e : ℝ) (r : ℕ) :=
  profile d C c r * (1+((4*r:ℕ):ℝ))^d * (1+B*2) +
    (profile d C c r+B*exp (-e*(r:ℝ)))

lemma profile_pos (d : ℕ) (p : 0 < C) (c : ℝ) (r : ℕ) : 0 < profile d C c r :=
  mul_pos p (exp_pos _)

lemma Frame.tail_bound (h : Frame w P₀ ω η C c) (l : Readout w P₀ η z L) (j : z ∈ Λ)
    {e : ℝ} (k : 0 ≤ b) (p : ‖W-Z‖ ≤ a*exp (-e*(r:ℝ))) (q : ‖W‖ ≤ a*2)
    (t : Local D (hood_sub : each Λ (2*r) z ⊆ Λ) W) (y : 2*r+r ≤ s) :
    ∃ B : Op (D.V Λ × G.V Λ), Local (D.pair G) (hood_sub : each Λ s z ⊆ Λ) B ∧
      ‖B-lift P₀ (L-(b:ℂ) • Z)‖ ≤ tail d C c (b*a) e r := by
  obtain ⟨A,g,n,m⟩ := h.combine l j k p q t
  have small : Small (each Λ (2*r) z) (4*r) := by
    rw [show 4*r=2*(2*r) by omega]
    exact each_small _ _ _
  obtain ⟨B,u,f⟩ := h.pull g small r (L-(b:ℂ) • Z)
  refine ⟨B,u.up (double_hood y) hood_sub,f.trans ?_⟩
  unfold tail
  rw [mul_assoc b a,mul_assoc b a]
  exact add_le_add (mul_le_mul_of_nonneg_left n
    (mul_nonneg (profile_pos _ h.coeff _ _).le (by positivity))) m

end Direct
end Gibbs
