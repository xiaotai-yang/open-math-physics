import Gibbs.Sandwich.Moment

/-! # All positions use the same patch width and filter strength -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}

open Direct Filter
variable {R k p : ℕ} {J C₀ e t : ℝ} {F : Family d} {H : Sample d}
  {w₀ : Vacuum ((Layout.data d).pair G)} {T₀ : State (G.V H.sites)}
  {W₀ : Op (Block H × G.V H.sites)} {O₀ : Op (Block H)}


lemma one (f : Direct.Frame w₀ W₀ (reference H) T₀ C c)
    (t₀ : Readout w₀ W₀ T₀ x O₀) (j : x ∈ H.sites)
    (b₀ : Bounds F R J) (u : H ∈ F) (y : DoubleAt F 2 6 s δ) (g : 0 ≤ δ)
    (m : Rows.minimum d R J 1 ≤ s) (z : Wide d k) (o : 7 ≤ s) (a : 0 < ε)
    (h : Parent.Localized H (boxAt H.sites x s) C₀ e) (v : 0 < C₀) (l : 0 < e)
    (c₁ : residualCost d s C c (budget d s δ C c) * (s:ℝ)^(k*(2*p)) ≤ ε^2)
    (c₂ : ∀ r : ℕ, s^k ≤ r →
      tailAt d s r C c C₀ e (Resolvent.scale d R s J δ C c) * (r:ℝ)^p ≤ ε) :
    Tiny ((Layout.data d).pair ((Layout.data d).pair G)) x p ε
      (remAt w₀ H W₀ x s (Resolvent.scale d R s J δ C c)) := by
  have w := patch_bound f t₀ j b₀ u y m g
  have r₀ : 1 ≤ s^k := Nat.one_le_pow _ _ (by omega)
  apply tiny r₀
  · exact root_error a p k s w c₁
  intro r p₀
  have kd := fit z o p₀
  have q := (Resolvent.scale_pos d R s J g f.coeff c).le
  obtain ⟨Z,a₀,b⟩ := tail f j (by omega : s ≤ r) (Resolvent.local_low h v l kd q)
  exact ⟨Z,a₀,(mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (r:ℝ)^p)).trans (c₂ r p₀)⟩

end Gibbs.Sandwich
