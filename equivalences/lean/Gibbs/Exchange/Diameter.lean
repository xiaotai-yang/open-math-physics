import Gibbs.Exchange.Exterior

/-! # A geometric certificate for contraction of arbitrary exterior conditions -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}

def replace (H : Sample d) (L : Interaction d) (t : HermitianOn H.sites L) : Sample d :=
  ⟨H.sites,H.cube,L,t⟩

variable {G : Region d} {M : ℝ} {L : Interaction d}

/-- Both boundary conditions can contain unrelated baths. -/
theorem diameter (k : Rate H R K c) (z : 0 < K)
    (t : HermitianOn H.sites L) (ib : Incident H.sites L J) (pos : 0 ≤ J)
    (j : T ⊆ H.sites) (l : T ⊆ W) (a : S ⊆ H.sites) (d₀ : W ⊆ S)
    (i : G ⊆ S) (u : Disjoint T G) (r : Identical H.sites G L H.D)
    (f : Affordable H.sites G (seam H.sites L W) R K c M) :
    Contraction.Diameter (replace H L t) j S (1 - Planar.reserve (4*(J*M))) := by
  intro B C X y n
  change Exterior H.sites S at B C
  let D := (replace H L t).energy
  change ‖(B.value D (localOp j X) - C.value D (localOp j X))/2‖ ≤ _
  have e : D.mat = total H.sites L := (replace H L t).energy_mat
  have h := start_background B C a e
  have p := prices (H:=H) (join B C) k z
    (first_register (ι:=H.Space) (κ:=Bath B.m) (μ:=ambient C))
    (second_register (ι:=H.Space) (κ:=Bath C.m) (μ:=ambient B))
    h t i u r d₀ j (embed_hermitian (leftOp (Bits T) (Bits T)) y)
    ((embed_norm _ _).trans n)
  rw [←initial_first B C D,←initial_second B C D]
  exact payment (H:=H) (join B C) h d₀ j l t ib pos X n p f

end Gibbs.Exchange
