import Gibbs.Sandwich.Test

/-! # The full remainder is small in operator norm, uniformly in the volume -/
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


open Direct

def passesAt (w : Vacuum G) (Λ : Region d) (x : Site d) (r : ℕ) :=
  w.successOn (hood_sub : each Λ (r+r) x ⊆ Λ)

def residualCost (d r : ℕ) (C c a : ℝ) := 2*Interchange.decay d 0 r C c + a

def rest (w : Vacuum (D.pair G)) (L : Op (D.V Λ × G.V Λ)) (x : Site d)
    (r : ℕ) (F : Op (D.V Λ)) : Op (D.V Λ × D.V Λ × G.V Λ) :=
  gate w L x * (F ⊗ₖ (show Op (D.V Λ × G.V Λ) from passesAt w Λ x r))

lemma small (f : Direct.Frame w L ψ τ C c) (t : Readout w L τ x O)
    (j : x ∈ Λ) (r : ℕ) {F : Op (D.V Λ)} (p : F.PosSemidef)
    (g : ‖F‖ ≤ 1) (q : 0 ≤ a) (u : Cap (F*O*F) a) :
    ‖rest w L x r F‖^2 ≤ residualCost d r C c a :=
  whole (D:=D) (G:=D.pair G) (v:=w) (L:=gate w L x)
    (gate_proj f x) (near_gate f j r) (readout f t) p g
      (upper (conjugate p (f.read t).1) q u)

variable {N : ℕ} {J : ℝ} {F : Family d} {H : Sample d}
  {w₀ : Vacuum ((Layout.data d).pair G)}
  {W : Op (Block H × G.V H.sites)} {T₀ : State (G.V H.sites)}
  {A : Op (Block H)}

theorem patch_bound (f : Direct.Frame w₀ W (reference H) T₀ C c)
    (t : Readout w₀ W T₀ x A) (j : x ∈ H.sites)
    (b : Bounds F N J) (u : H ∈ F) (p : DoubleAt F 2 6 s δ)
    (h : Rows.minimum d N J 1 ≤ s) (g : 0 ≤ δ) :
    let R := Resolvent.low (Resolvent.energy H x s) (Resolvent.scale d N s J δ C c)
    ‖rest w₀ W x s R‖^2 ≤
      residualCost d s C c (budget d s δ C c) := by
  have y := (Resolvent.scale_pos d N s J g f.coeff c).le
  have k := Parent.region_psd H.energy (boxAt H.sites x s)
  exact small f t j s (Resolvent.pos k y) (Resolvent.bound k y)
    ((exp_pos _).le.trans (Resolvent.budget_floor d s g f.coeff c))
    (Resolvent.suppress f t j b u p h g)

end Gibbs.Sandwich
