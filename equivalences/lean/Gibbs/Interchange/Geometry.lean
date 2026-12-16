import Gibbs.Interchange.Action
import Gibbs.Register.Triple

/-! # Permutation of layers preserves every spatial support -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Register Purity Alignment Double Remote Refinement
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d}
  {U U₀ : Op (G.V Λ)} {v : Vacuum G} {W₀ : Op (D.V Λ × G.V Λ)}
  {L M : Op (D.V Λ × G.V Λ)}


lemma unchanged (D G : Layout d) (Λ : Region d) :
    Travels (D.pair (D.pair G)) (transposer (D.V Λ) (G.V Λ)) 0 := by
  apply by_triples
  intro I i A B Y
  erw [back,trans_herm (μ:=D.V Λ) (κ:=G.V Λ)]
  have k := exchange (D.incl i A) (D.incl i B) (G.incl i Y)
  rw [act,trans_herm] at k
  erw [k]
  exact ((Local.at D i B).both ((Local.at D i A).both (Local.at G i Y))).up (sub_hood i) _

lemma trans_local {X : Op (D.V Λ × D.V Λ × G.V Λ)}
    (h : Local (D.pair (D.pair G)) i X) :
    Local (D.pair (D.pair G)) i (act (transposer (D.V Λ) (G.V Λ)) X) := by
  have k := unchanged D G Λ _ h
  erw [back,trans_herm (μ:=D.V Λ) (κ:=G.V Λ)] at k
  erw [act,trans_herm (μ:=D.V Λ) (κ:=G.V Λ)]
  apply k.up _ i
  intro y p
  obtain ⟨_,z,l,g⟩ := mem_hood.mp p
  have e : y = z := funext fun a => by have := g a; omega
  exact e.symm ▸ l

end Gibbs.Interchange
