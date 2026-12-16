import Gibbs.Contract.Bound

/-! # The register exchange preserves polynomial localization -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}
variable {U V L M : Op (D.V Λ)} {f : Op (D.V Λ) → Op (D.V Λ)}
open Rotation Refinement Interchange
variable {W : Op (D.V Λ × G.V Λ)}


lemma spreads_change (g : W ∈ unitary _) (q : QuasiLocal (D.pair G) W C c) :
    Spreads (D.pair (D.pair G)) (Λ:=Λ) (act (change W)) C c := by
  refine ⟨fun A => (act_norm (unit g) A).le,?_,?_⟩
  · intro A B
    rw [←act_sub]
    exact (act_norm (unit g) _).le
  intro x m A l n k
  obtain ⟨Y,p,_,h⟩ := localized g q l (each_small Λ x (2*m)) m
  refine ⟨Y,p.up ?_ hood_sub,h⟩
  exact double_hood (by omega)

lemma moved (v : Good d p C c b) (g : W ∈ unitary _)
    (q : QuasiLocal (D.pair G) W C c) {L : Op (D.V Λ × D.V Λ × G.V Λ)}
    (h : Tiny (D.pair (D.pair G)) x p a L) :
    Tiny (D.pair (D.pair G)) x p (a*b) (act (change W) L) :=
  v (spreads_change g q) h

lemma down (v : Good d p C c b) (g : W ∈ unitary _)
    (q : QuasiLocal (D.pair G) W C c)
    {L : Op (D.V Λ × D.V Λ × G.V Λ)} (h : Tiny (D.pair (D.pair G)) x p a L)
    {τ : State (D.V Λ)} (u : Alignment.Pure τ) :
    Tiny (D.pair G) x p (a*b) (take u (act (change W) L)) :=
  preserves u (moved v g q h)

end Gibbs.Contract
