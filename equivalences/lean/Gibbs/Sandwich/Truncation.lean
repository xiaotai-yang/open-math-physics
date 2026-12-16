import Gibbs.Sandwich.Support

/-! # The remainder is localized even before restricting its input -/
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
variable {W₁ : Op (D.V Λ × G.V Λ)}


open Direct
lemma tail (f : Direct.Frame w W ψ τ C c) (j : x ∈ Λ) (k : s ≤ r)
    (u : ∃ V, Local D (hood_sub : each Λ (2*r) x ⊆ Λ) V ∧ ‖V‖ ≤ 1 ∧ ‖V-O‖ ≤ ε) :
    ∃ Z : Joint D G Λ,
      Local (D.pair (D.pair G)) (hood_sub : each Λ (2*r) x ⊆ Λ) Z ∧
      ‖Z-error w W x s O‖ ≤ Interchange.decay d 0 r C c + ε := by
  obtain ⟨V,v,g,h⟩ := u
  obtain ⟨Y,l,a⟩ := near_test f j r
  have b : Projection (passesAt w Λ x s) := w.passes _
  have o : Local (D.pair G) (hood_sub : each Λ (2*r) x ⊆ Λ) (passesAt w Λ x s) :=
    (Local.at (D.pair G) (hood_sub : each Λ (s+s) x ⊆ Λ) _).up (each_up k _ _) _
  let F := passesAt w Λ x s
  refine ⟨Y * (V ⊗ₖ F),l.mul (v.both o),?_⟩
  have t : ‖test w W x‖ ≤ 1 := (gate_proj f x).bound
  exact approx_mult t ((cut_norm _ b).trans g) a (product_close h b)

lemma single (w : Vacuum (D.pair G)) (W : Op (D.V Λ × G.V Λ)) (x : Site d)
    (s : ℕ) (k : O.PosSemidef) (q : 0 ≤ b) (Y : Op (D.V Λ)) :
    let R := Resolvent.low O b
    test w W x * source w Y =
      error w W x s R * source w ((1+(b:ℂ) • O)*Y) := by
  intro R
  change _ = (test w W x * (R ⊗ₖ passesAt w Λ x s)) *
    (((1+(b:ℂ) • O)*Y) ⊗ₖ (w.state Λ).mat)
  rw [Matrix.mul_assoc,←mul_kronecker_mul,←Matrix.mul_assoc R,Resolvent.left k q,
    one_mul,passesAt,keeps]
  rfl

end Gibbs.Sandwich
