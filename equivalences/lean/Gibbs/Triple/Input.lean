import Gibbs.Triple.Guard

/-! # Local data and auxiliary projections in the input coordinates -/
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

abbrev undoOn (h : Range (D.pair G) (Λ := Λ) U₀ s) :=
  pull (map_unitary (input D G Λ) h.unit)

abbrev atData (h : Range (D.pair G) (Λ := Λ) U₀ s) (i : S ⊆ Λ) :=
  (undoOn h).comp ((data (D.V Λ) (G.V Λ)).comp (D.incl i))

abbrev gate (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) := undoOn h (checkAt w h z)

lemma atData_local (h : Range (D.pair G) (Λ := Λ) U₀ s) (i : S ⊆ Λ) (A : Op (D.V S)) :
    Placed (D.pair G) (input D G Λ) (hood_sub : hood Λ S s ⊆ Λ) (atData h i A) := by
  rw [atData,StarAlgHom.comp_apply,StarAlgHom.comp_apply,undoOn,pull_apply]
  exact (main (Local.at D i A)).pull h.pull

lemma gate_local (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) :
    Placed (D.pair G) (input D G Λ) (hood_sub : hood Λ {z} (4*s) ⊆ Λ) (gate w h z) := by
  rw [gate,undoOn,pull_apply]
  exact ((check_local w h z).pull h.pull).up (double_hood (by omega)) _

lemma gate_proj (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) : Projection (gate w h z) := (check_projection w h z).embed _

lemma gate_idle (w : Vacuum (D.pair G)) (h : Range (D.pair G) (Λ := Λ) U₀ s)
    (z : Site d) (i : S ⊆ Λ) (A : Op (D.V S)) :
    Commute (atData h i A) (gate w h z) := (check_idle w h z (D.incl i A)).map (undoOn h)

end Gibbs.Triple
