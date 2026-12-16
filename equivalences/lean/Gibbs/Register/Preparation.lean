import Gibbs.Register.GridCircuit
import Gibbs.Register.Readout

/-! # One boundary test gives unitary preparation at a fixed scale -/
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
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
open Grid
variable {H : Sample d} {ε : ℝ} {p : Site d} {P : Region d} {z : ℕ}

def Prepared (H : Sample d) (P : Pack d) (r s : ℕ) (ε : ℝ) :=
  ∃ (W : Op (Block H × P.layout.V H.sites))
    (u : Range ((Layout.data d).pair P.layout) (Λ := H.sites) W r),
    LocalError H ((readout (zeroData d) P (Λ := H.sites) u.unit).onAlgebra
      (leftOp _ _)) H.sites s ε

lemma from_preparation (b : Prepares H z n ε) :
    Prepared H (memory d (4^d)) (4^d * (6*z)) (n*z) ε := by
  obtain ⟨f,l,h⟩ := b
  obtain ⟨W,u,k⟩ := (circuit l).read (zeroData d)
  refine ⟨W,u,fun Y y t c => ?_⟩
  have v := h ((zeroData d).state H.sites) y t c
  exact Within.relax ((k.restrict (sites y)).trans v) (by simp)

def distance (d s : ℕ) := 4^d * (6*mesh d s)

theorem _root_.Gibbs.Bounds.unitary_preparation {F : Family d} {R : ℕ} {J : ℝ}
    (b : Bounds F R J) (M : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ G ⊆ F, ∀ s : ℕ, 0 < s → R ≤ s →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → BoundaryAt G (aspect d) s δ →
      ∀ H ∈ G, Prepared H (memory d (4^d)) (distance d s) (M*mesh d s)
        (C*(δ^4+exp (-c*s))) := by
  obtain ⟨C,c,p,q,h⟩ := b.prepare M
  exact ⟨C,c,p,q,fun G sub s i j δ x y v H w => from_preparation (h G sub s i j δ x y v H w)⟩

end Register
end Gibbs
