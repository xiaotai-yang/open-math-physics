import Gibbs.Sandwich.Identity

/-! # Exact splitting into a local multiplier and the uniform remainder -/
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


abbrev Joint (D G : Layout d) (Λ : Region d) := Op (D.V Λ × (D.pair G).V Λ)

def test (w : Vacuum (D.pair G)) (W : Op (D.V Λ × G.V Λ)) (x : Site d) :
    Joint D G Λ := gate w W x

def error (w : Vacuum (D.pair G)) (W : Op (D.V Λ × G.V Λ)) (x : Site d)
    (s : ℕ) (R : Op (D.V Λ)) : Joint D G Λ := rest w W x s R

def source (w : Vacuum (D.pair G)) (Y : Op (D.V Λ)) : Joint D G Λ :=
  Y ⊗ₖ (w.state Λ).mat

abbrev main (D G : Layout d) (Λ : Region d) := leftOp (D.V Λ) ((D.pair G).V Λ)

def coefficient (w : Vacuum (D.pair G)) (W : Op (D.V Λ × G.V Λ)) (x : Site d)
    (b : ℝ) (R : Op (D.V Λ)) : Joint D G Λ :=
  (b:ℂ) • (test w W x * main D G Λ R)

theorem identity (w : Vacuum (D.pair G)) (W : Op (D.V Λ × G.V Λ)) (x : Site d)
    (s : ℕ) (k : O.PosSemidef) (q : 0 ≤ b) (Y : Op (D.V Λ)) :
    let R := Resolvent.low O b
    test w W x * source w Y = error w W x s R * source w Y +
      coefficient w W x b R * main D G Λ O * source w Y :=
  split_gram k q (support w (hood_sub : Direct.each Λ (s+s) x ⊆ Λ) Y) (test w W x)

lemma source_l (w : Vacuum (D.pair G)) (A B : Op (D.V Λ)) :
    main D G Λ A * source w B = source w (A*B) := by
  rw [main,source,source,left_test,←mul_kronecker_mul,one_mul]

end Gibbs.Sandwich
