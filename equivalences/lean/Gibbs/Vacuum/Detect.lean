import Gibbs.Vacuum.Widen

/-! # A local prediction of every circuit input failure -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
namespace Vacuum
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
variable {D : Layout d} {v : Vacuum D} {i : I ⊆ Λ} {t : T ⊆ Λ} {ω : State (D.V Λ)} {δ ε : ℝ}
variable {G : Layout d} {ρ σ : State (D.V Λ)} {ξ : State (D.V Λ × G.V Λ)}
  {ζ : ℝ} {W : Op (D.V Λ × G.V Λ)}

def Detects (D : Layout d) {I T Λ : Region d} (σ : State (D.V Λ))
    (i : I ⊆ Λ) (t : T ⊆ Λ) (δ : ℝ) :=
  ∃ X, ‖X‖ ≤ 1 ∧ (σ.mean (D.incl t X)).re ≤ δ ∧
    Decouples.{0} (D.incl i) (σ.onAlgebra (D.incl i)) (D.incl t X)

lemma detects_data {H : Sample d} {i : I ⊆ H.sites} {t : T ⊆ H.sites}
    (k : Certificate H i t δ) : Detects (Layout.data d) (reference H) i t δ := by
  obtain ⟨X,n,_,a,b⟩ := k
  exact ⟨X,n,a,b⟩

def dataState (ξ : State (D.V Λ × G.V Λ)) :=
  ξ.onAlgebra (leftOp (D.V Λ) (G.V Λ))

def replace (ρ : State (D.V Λ)) (ξ : State (D.V Λ × G.V Λ)) :=
  ρ.prod (ξ.onAlgebra (rightOp (D.V Λ) (G.V Λ)))

lemma detect_null (k : Detects D σ i t δ)
    (h : Within ((dataState (D := D) (G := G) ξ).onAlgebra (D.incl t))
      (σ.onAlgebra (D.incl t)) ε)
    (j : Within (ρ.onAlgebra (D.incl i)) (σ.onAlgebra (D.incl i)) ζ)
    (p : Projection W) (a : Local (D.pair G) i W) (b : ξ.mean W = 0) :
    ((replace (D := D) (G := G) ρ ξ).mean W).re ≤ 2*(δ+ε)+ζ := by
  obtain ⟨X,n,c,m⟩ := k
  obtain ⟨Y,e⟩ := local_levels a
  have u := mean_le h n
  rw [State.onAlgebra_mean,State.onAlgebra_mean,dataState,State.onAlgebra_mean] at u
  rw [← e] at p b ⊢
  exact null_weight m (u.trans (add_le_add_left c ε)) j (from_map p) b

end Vacuum
end Register
end Gibbs
