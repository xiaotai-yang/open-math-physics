import Gibbs.Triple.Registers

/-! # A test on either copy keeps its support on the shared auxiliary system -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}
variable {W₀ U₀ X₀ : Op (D.V Λ × G.V Λ)} {A₀ B₀ : Op (D.V Λ)}
  {η : State (G.V Λ)} {ω : State (D.V Λ)}

lemma second (h : Local (D.pair G) i X₀) :
    Placed (D.pair G) (spare D G Λ) i (input D G Λ X₀) := by
  obtain ⟨Z,rfl⟩ := h
  change Placed _ _ _ (active _ _ (tensorOp (D.incl i) (G.incl i) Z))
  induction Z using tensor_induction with
  | zero =>
    rw [map_zero,map_zero,←map_zero (spare D G Λ)]
    exact placed _ (Local.zero _ _)
  | add X Y l q => rw [map_add,map_add]; exact .add l q
  | tensor X Y =>
    rw [tensor_test,exchanged]
    exact .term ((Local.at G i Y).right D) (lr _ _ _)

lemma original (h : Local (D.pair G) i X₀) :
    Placed (D.pair G) (input D G Λ) i (spare D G Λ X₀) := by
  obtain ⟨Z,rfl⟩ := h
  change Placed _ _ _ (other _ _ (tensorOp (D.incl i) (G.incl i) Z))
  induction Z using tensor_induction with
  | zero =>
    rw [map_zero,map_zero,←map_zero (input D G Λ)]
    exact placed _ (Local.zero _ _)
  | add X Y l q => rw [map_add,map_add]; exact .add l q
  | tensor X Y =>
    rw [tensor_test,exchanged']
    exact .term ((Local.at G i Y).right D) (unused _)

lemma main (h : Local D i A₀) :
    Placed (D.pair G) (input D G Λ) i (data (D.V Λ) (G.V Λ) A₀) := by
  rw [←on_data]
  exact placed _ (h.left G)

end Gibbs.Triple
