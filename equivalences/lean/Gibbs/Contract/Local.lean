import Gibbs.Contract.Map

/-! # A partial expectation preserves every support and every spatial moment -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}


variable {τ : State (D.V Λ)} {L : Op (D.V Λ × G.V Λ)}

lemma supported (h : Alignment.Pure τ) (l : Local (D.pair G) i L) :
    Local G i (take h L) := by
  obtain ⟨U,v⟩ := l
  have g : tensorOp (D.incl i) (G.incl i) U = L := v
  rw [←g]
  clear g v
  change Op (D.V I × G.V I) at U
  induction U using tensor_induction with
  | zero => rw [map_zero,map_zero];exact Local.zero _ _
  | add U V a b => rw [map_add,map_add];exact a.add b
  | tensor A B =>
    rw [tensor_test,tensor]
    exact Shell.scale (Local.at _ _ _) _

lemma preserves (h : Alignment.Pure τ) (l : Tiny (D.pair G) x p a L) :
    Tiny G x p a (take h L) := by
  refine ⟨(bound h L).trans l.1,fun n i => ?_⟩
  obtain ⟨U,g,k⟩ := l.2 n i
  refine ⟨take h U,supported h g,?_⟩
  rw [←map_sub]
  exact (mul_le_mul_of_nonneg_right (bound h _) (by positivity : 0 ≤ (n:ℝ)^p)).trans k

end Gibbs.Contract
