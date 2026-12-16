import Gibbs.JumpPatch.Small

/-! # Small error in each prescribed spatial moment for the physical patch -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.JumpPatch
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

open Sandwich GramLine


lemma patch_bound (f : Direct.Frame w₀ W₀ (reference H) T₀ C c)
    (t₀ : Readout w₀ W₀ T₀ x O₀) (j : x ∈ H.sites)
    (b₀ : Bounds F R J) (u : H ∈ F) (y : DoubleAt F 2 6 s δ) (g : 0 ≤ δ)
    (m : Rows.minimum d R J 1 ≤ s) (o : 1 ≤ s) (v : 0 < C₀) :
    ‖errorAt w₀ H W₀ x s (height d R s J C₀ δ C c)‖^2 ≤
      2 * residualCost d s C c (budget d s δ C c) := by
  have a := height_nonneg d R s J C₀ g f.coeff c
  have h := (exp_pos _).trans_le (Resolvent.budget_floor d s g f.coeff c)
  have k := psd H.energy (boxAt H.sites x s)
  apply (small f t₀ j s (Resolvent.pos k a) (Resolvent.bound k a) (mul_nonneg zero_le_two h.le)
    (framed f t₀ j b₀ u y g m o v)).trans
  unfold residualCost
  linarith [Interchange.decay_nonneg d 0 s f.coeff c]

lemma one (f : Direct.Frame w₀ W₀ (reference H) T₀ C c)
    (t₀ : Readout w₀ W₀ T₀ x O₀) (j : x ∈ H.sites)
    (b₀ : Bounds F R J) (u : H ∈ F) (y : DoubleAt F 2 6 s δ) (g : 0 ≤ δ)
    (m : Rows.minimum d R J 1 ≤ s) (z : Wide d k) (o : 7 ≤ s) (a : 0 < ε)
    (h : Localized H x s C₀ e) (v : 0 < C₀)
    (c₁ : residualCost d s C c (budget d s δ C c) * (s:ℝ)^(k*(2*p)) ≤ ε^2/2)
    (c₂ : ∀ r : ℕ, s^k ≤ r →
      tailAt d s r C c C₀ e (height d R s J C₀ δ C c) * (r:ℝ)^p ≤ ε) :
    Tiny ((Layout.data d).pair ((Layout.data d).pair G)) x p ε
      (errorAt w₀ H W₀ x s (height d R s J C₀ δ C c)) := by
  have w := patch_bound f t₀ j b₀ u y g m (by omega) v
  apply tiny (show 1 ≤ s^k from Nat.one_le_pow _ _ (by omega))
  · exact root_error a p k s w (by linarith)
  intro r p₀
  have kd := fit z o p₀
  have q := height_nonneg d R s J C₀ g f.coeff c
  have k₀ := Resolvent.nearby (B:=Layout.data d) (U:=patch H x s)
    (i:=(hood_sub : each H.sites (2*r) x ⊆ H.sites)) (psd _ _) (h r kd) q
  obtain ⟨Z,a₀,b⟩ := tail f j (by omega : s ≤ r) k₀
  exact ⟨Z,a₀,(mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (r:ℝ)^p)).trans (c₂ r p₀)⟩

end Gibbs.JumpPatch
